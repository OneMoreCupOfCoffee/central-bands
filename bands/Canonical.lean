import MinimumScore
import OptimalFlow
import Factor

/-!
Construct a scored factor from just a finite order and a positive
probability distribution. The score is the unique minimizer and
has mean zero. The flow witness does not enter its definition.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [PartialOrder V] [Fintype V]

def score (p : V → ℝ) (hp : ∀ x, 0 < p x) : V → ℝ :=
  (minimum_score p hp).exists.choose

theorem score_rise (p : V → ℝ) (hp : ∀ x, 0 < p x) :
    ∀ x y, x < y → score p hp x + 1 ≤ score p hp y :=
  (minimum_score p hp).exists.choose_spec.1

theorem score_optimal (p : V → ℝ) (hp : ∀ x, 0 < p x) :
    ∀ Z : V → ℝ, (∀ x y, x < y → Z x + 1 ≤ Z y) →
       (∑ x, p x * (score p hp x)^2) ≤ ∑ x, p x * (Z x)^2 :=
  (minimum_score p hp).exists.choose_spec.2

theorem score_zero (p : V → ℝ) (hp : ∀ x, 0 < p x) :
    ∑ x, p x * score p hp x = 0 := by
  obtain ⟨g,_,_,_,e⟩ := optimal_flow p _ hp (score_rise p hp) (score_optimal p hp)
  simp only [← e,sum_sub_distrib,incoming,outgoing]
  exact sub_eq_zero.mpr sum_comm

theorem variance_fit (p : V → ℝ) (hp : ∀ x, 0 < p x) (Z : V → ℝ)
    (hz : ∀ x y, x < y → Z x + 1 ≤ Z y) :
    (∑ x, p x * (score p hp x)^2) ≤ ∑ x, p x * (Z x - ∑ v, p v*Z v)^2 := by
  apply score_optimal p hp
  intro x y xy
  linarith only [hz x y xy]

def canonical (p : V → ℝ) (hp : ∀ x, 0 < p x) (mass : (∑ x, p x) = 1) : Factor :=
  let h := optimal_flow p _ hp (score_rise p hp) (score_optimal p hp)
  Factor.ofFlow p (score p hp) h.choose hp mass (score_rise p hp)
    h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.1 h.choose_spec.2.2.2

#print axioms score_rise
#print axioms score_optimal
#print axioms score_zero
#print axioms variance_fit
#print axioms canonical
end
end Bands
