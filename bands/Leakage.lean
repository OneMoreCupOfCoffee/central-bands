import Currents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Decay is needed for the divergence of the wrong sign, not all incoming
errors. A small error can flip the sign only near the cut, or when the
multiplier is exponentially small.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

theorem absorb {b a k z : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (hb : |z| ≤ b) :
    2*b * (a * Real.exp (-k*b)) ≤ (4/k) * a * Real.exp (-k*|z|/2) := by
  have e : k*b/2 ≤ Real.exp (k*b/2) := by
    linarith only [Real.add_one_le_exp (k*b/2)]
  have u : 2*b ≤ (4/k) * Real.exp (k*b/2) := by
    field_simp
    rw [mul_comm b k]
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ a * Real.exp (-k*b)))
  rw [show 4/k * Real.exp (k*b/2) * (a * Real.exp (-k*b)) =
    (4/k)*a*(Real.exp (k*b/2)*Real.exp (-k*b)) by ring, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hb hk.le])

variable {V : Type} [Fintype V] (f : V → V → ℝ) (z : V → ℝ) (x : V)
variable {p b r₀ k a : ℝ}

theorem sign_bound (hp : 0 ≤ p) (hb : 1 ≤ b) (hr : 0 ≤ r₀)
    (hin : |incoming f x - p*(1+z x*r₀/2)| ≤ p*b*r₀)
    (hout : outgoing f x = p*(1-z x*r₀/2)) :
    defect f z x ≤ 2*p*b*r₀ ∧ (0 < defect f z x → |z x| ≤ b) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hin
  have nn : 0 ≤ p*r₀ := mul_nonneg hp hr
  have two : 0 ≤ 2*p*b*r₀ := by
    have : 0 ≤ b := by linarith
    positivity
  unfold defect
  rw [hout]
  split
  · rename_i low
    constructor
    · refine max_le ?_ two
      linarith only [hi,mul_nonneg (sub_nonneg.mpr (show z x ≤ b by linarith)) nn]
    intro h
    rw [lt_max_iff] at h
    have pos := h.resolve_right (lt_irrefl _)
    apply abs_le.mpr
    refine ⟨?_,by linarith⟩
    by_contra! wrong
    linarith only [hi,pos,mul_nonneg (sub_nonneg.mpr wrong.le) nn]
  rename_i high
  constructor
  · refine max_le ?_ two
    linarith only [lo,mul_nonneg (show 0 ≤ z x+b by linarith) nn]
  intro h
  rw [lt_max_iff] at h
  have pos := h.resolve_right (lt_irrefl _)
  apply abs_le.mpr
  refine ⟨by linarith,?_⟩
  by_contra! wrong
  linarith only [lo,pos,mul_nonneg (sub_nonneg.mpr wrong.le) nn]

theorem decay_at_cut (hp : 0 ≤ p) (hb : 1 ≤ b) (hr : 0 ≤ r₀)
    (hin : |incoming f x - p*(1+z x*r₀/2)| ≤ p*b*r₀)
    (hout : outgoing f x = p*(1-z x*r₀/2))
    (ha : 0 ≤ a) (hk : 0 < k) (decay : r₀ ≤ a*Real.exp (-k*b)) :
    defect f z x ≤ p*((4/k)*a*Real.exp (-k*|z x|/2)) := by
  obtain ⟨bound,where'⟩ := sign_bound f z x hp hb hr hin hout
  by_cases pos : 0 < defect f z x
  · refine bound.trans ?_
    rw [show 2*p*b*r₀ = p*(2*b*r₀) by ring]
    apply mul_le_mul_of_nonneg_left _ hp
    exact le_trans (mul_le_mul_of_nonneg_left decay (by linarith))
      (absorb ha hk (where' pos))
  exact (le_of_not_gt pos).trans (by positivity)

theorem lifted_decay {m : ℕ} (μ d : V → ℝ) (g : V → V → ℝ) (Y : V → ℝ)
    (i : Fin (m+1)) (hd : ∀ u, (m:ℝ) < 4*d u)
    (hμ : 0 ≤ μ x) (hb : 1 ≤ b)
    (hin : incoming g x = μ x * (d x + Y x/2))
    (hout : outgoing g x = μ x * (d x - Y x/2))
    (perturb : |change m d g x i| ≤ μ x*b*r m (d x) i.val)
    (ha : 0 ≤ a) (hk : 0 < k) (decay : r m (d x) i.val ≤ a*Real.exp (-k*b)) :
    defect (lifted m μ d g) (total m Y) (x,i) ≤
      μ x*((4/k)*a*Real.exp (-k*|Y x + c m i.val|/2)) := by
  obtain ⟨I,O⟩ := actual_balance m μ d g hd x i (Y x) hin hout
  apply decay_at_cut (lifted m μ d g) (total m Y) (x,i) hμ hb
    (r_pos (hd x) i.val).le _ O ha hk decay
  rw [I]
  unfold total
  rw [add_sub_cancel_left]
  exact perturb

#print axioms lifted_decay
#print axioms absorb
#print axioms sign_bound
#print axioms decay_at_cut
end
end Bands
