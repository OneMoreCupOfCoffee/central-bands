"""Exact counts and floating normal diagnostics for asymmetric products.

Run python -B bands/asymmetric.py. See Asymmetric.md for the coupling
proving optimality of the counts and for the interval convention.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import accumulate
import json
from math import erf, erfc, prod, sqrt
from pathlib import Path


SIZES = (50, 53, 100, 200, 400, 800, 1598, 1600)
PERIOD = (1, 2, 4, 9)


def add_component(counts, mean, opt, band):
    """All counts already include multiplicity of identical components."""
    # A rank contributes its count once, at the first h including it.
    for h, value in enumerate(sorted(counts, reverse=True), 1):
        opt[h] += value
    a, b = mean.numerator, mean.denominator
    for rank, value in enumerate(counts):
        d = 2 * (rank * b - a)
        # Smallest positive integer h for -b*h <= d < b*h.
        h = d // b + 1 if d >= 0 else (b - 1 - d) // b
        assert h >= 1 and -b*h <= d < b*h and not -b*(h-1) <= d < b*(h-1)
        band[h] += value


def counted(n, components):
    opt, band = ([0] * (2*n + 2) for _ in range(2))
    for counts, mean in components:
        add_component(counts, mean, opt, band)
    return list(accumulate(opt)), list(accumulate(band))


def disconnected_counts(n):
    """Row m counts all components with m active stars and n-m isolated sites."""
    opt, band = ([0] * (2*n + 2) for _ in range(2))
    multiplicity = 1
    for m in range(n+1):
        row = [multiplicity]
        for k in range(m):
            row.append(row[-1] * (4*(m-k)) // (k+1))
        assert sum(row) == multiplicity * 5**m
        add_component(row, Q(4*m, 5), opt, band)
        multiplicity = multiplicity * (n-m) // (m+1)
    # At m=n, the row is the rank vector of n full stars.
    return (list(accumulate(opt)), list(accumulate(band))), row


def mixed_rows():
    """Integer coefficients of ∏(1+k_i t) for a periodic list of leaf counts."""
    counts, mean, variance = [1], Q(0), Q(0)
    for n in range(1, max(SIZES)+1):
        k = PERIOD[(n-1) % len(PERIOD)]
        counts = [1] + [x+k*y for x, y in zip(counts[1:]+[0], counts)]
        mean += Q(k, k+1)
        variance += Q(k, (k+1)**2)
        if n in SIZES:
            assert prod(1 + PERIOD[i % len(PERIOD)] for i in range(n)) == sum(counts)
            assert Q(sum(i*v for i, v in enumerate(counts)), sum(counts)) == mean
            assert Q(sum(i*i*v for i, v in enumerate(counts)), sum(counts))-mean**2 == variance
            yield n, counts, mean, variance


def approx(x):
    return float(format(x, '.9g'))


def scaled(count, total, s, g, upper):
    # Compare complementary tails when the normal probability is near one.
    delta = count / total - g if g < .5 else upper - (total-count) / total
    return s * delta / g


def summarize(kind, n, total, variance, opt, band):
    assert opt[-1] == band[-1] == opt[n+1] == total and opt[0] == band[0] == 0
    assert all(opt[j] - opt[j-1] >= opt[j+1] - opt[j] >= 0 for j in range(1, 2*n+1))
    assert all(0 < band[j] <= opt[j] and band[j-1] <= band[j] for j in range(1, 2*n+2))
    digest = sha256()
    worst_band, worst_opt, worst_center = 1, 1, 1
    s = float(variance)
    rows = [None]
    for h in range(1, 2*n+2):
        w, b = opt[h], band[h]
        digest.update(f'{h},{w},{b}\n'.encode('ascii'))
        z = h / sqrt(8*s)
        g, upper = erf(z), erfc(z)
        werr, berr = scaled(w, total, s, g, upper), scaled(b, total, s, g, upper)
        rows.append((werr, berr, g))
        if abs(werr) > abs(rows[worst_opt][0]):
            worst_opt = h
        if abs(berr) > abs(rows[worst_center][1]):
            worst_center = h
        # Maximize the exact ratio without floating division.
        if w*band[worst_band] > opt[worst_band]*b:
            worst_band = h
    samples = {1, 2, round(sqrt(s)), round(sqrt(n)), worst_opt, worst_center, worst_band}
    def witness(h):
        ew, eb, g = rows[h]
        return dict(h=h, optimum=approx(opt[h]/total), band=approx(band[h]/total),
                    normal=approx(g), S_opt_over_band_minus_one=approx(s*((opt[h]-band[h])/band[h])),
                    S_opt_over_normal_minus_one=approx(ew), S_band_over_normal_minus_one=approx(eb))
    out = dict(product=kind, n=n, S=str(variance), h_checked=2*n+1,
               h_with_strict_gap=sum(w > b for w, b in zip(opt, band)),
               h_max_opt_over_band=worst_band, h_max_abs_opt_over_normal_error=worst_opt,
               h_max_abs_band_over_normal_error=worst_center, rows_sha256=digest.hexdigest(),
               witnesses=[witness(h) for h in sorted(samples)])
    if n % 5 == 3 and kind in ('star4', 'dual4'):
        k = n//5
        exact = Q(opt[1], band[1])
        assert exact == Q(4*(k+1), 4*k+3)
        out['h1_exact_opt_over_band'] = str(exact)
    if n % 5 == 0 and kind == 'star4':
        m = n//5
        exact = Q(opt[2]-band[2], band[2])
        assert exact == Q(3*m, (4*m+1)*(2*m+1))
        out['h2_exact_S_opt_over_band_minus_one'] = str(variance * exact)
    return out


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    report = []
    for n, mixed, mmean, svar in mixed_rows():
        # Compute the isolated mixture and save its final component to
        # compare with the full star product and its order dual.
        disconnected, counts = disconnected_counts(n)
        mean = Q(4*n, 5)
        star = counted(n, [(counts, mean)])
        dual = counted(n, [(counts[::-1], n-mean)])
        assert star[0] == dual[0]
        if n % 5:
            assert star[1] == dual[1]
        report.append(summarize('star4', n, 5**n, Q(4*n, 25), *star))
        report.append(summarize('dual4', n, 5**n, Q(4*n, 25), *dual))
        report.append(summarize('periodic', n, sum(mixed), svar, *counted(n, [(mixed, mmean)])))
        report.append(summarize('star4_plus_isolate', n, 6**n, Q(2*n, 15), *disconnected))

    def peak(key):
        r, w = max(((r, w) for r in report for w in r['witnesses']),
                   key=lambda rw: abs(rw[1][key]))
        return dict(product=r['product'], n=r['n'], h=w['h'], signed_value=w[key])
    stats = dict(products=len(report), pairs=sum(r['h_checked'] for r in report),
                 strict_gaps=sum(r['h_with_strict_gap'] for r in report),
                 largest_scaled_gap=peak('S_opt_over_band_minus_one'),
                 largest_abs_scaled_opt_normal_error=peak('S_opt_over_normal_minus_one'),
                 largest_abs_scaled_band_normal_error=peak('S_band_over_normal_minus_one'))
    result = dict(summary=stats, leaf_period=PERIOD,
                  details='See Asymmetric.md. Counts, membership, and optimum/band order are exact. '
                          'Probabilities, Gaussian comparisons, and scaled values use binary64, '
                          'displayed to 9 significant digits. Scaled quantities are S*(ratio-1).',
                  products=report)
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(result, indent=2, allow_nan=False)+'\n', encoding='utf-8')
    print(json.dumps(stats))


if __name__ == '__main__':
    main()
