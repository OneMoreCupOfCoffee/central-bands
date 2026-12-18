import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Positive weights make the energy coercive and strictly convex. The
score counting predecessors supplies a feasible compact sublevel set.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [PartialOrder V] [Fintype V]

private theorem first_score :
    ∃ Y : V → ℝ, ∀ x y, x < y → Y x + 1 ≤ Y y := by
  let s := fun x : V => univ.filter (fun z => z ≤ x)
  refine ⟨fun x => (s x).card,?_⟩
  intro x y lt
  have sub : s x ⊂ s y := by
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hz).2).trans lt.le⟩
    intro h
    have hy : y ∈ s y := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    exact lt.not_ge (mem_filter.mp (h hy)).2
  change ((s x).card : ℝ) + 1 ≤ ((s y).card : ℝ)
  exact_mod_cast (show (s x).card + 1 ≤ (s y).card from card_lt_card sub)

omit [Fintype V] in
private theorem scores_closed :
    IsClosed {Y : V → ℝ | ∀ x y, x < y → Y x + 1 ≤ Y y} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun x => isClosed_iInter (fun y => isClosed_iInter (fun _ =>
    isClosed_le ((continuous_apply x).add continuous_const) (continuous_apply y))))

theorem minimum_score (p : V → ℝ) (hp : ∀ x, 0 < p x) :
    ∃! Y : V → ℝ, (∀ x y, x < y → Y x + 1 ≤ Y y) ∧
      ∀ Z : V → ℝ, (∀ x y, x < y → Z x + 1 ≤ Z y) →
        (∑ x, p x * (Y x)^2) ≤ ∑ x, p x * (Z x)^2 := by
  obtain ⟨R,rise⟩ := first_score (V := V)
  let energy (Z : V → ℝ) := ∑ x, p x * (Z x)^2
  have cont : Continuous energy := continuous_finsetSum _ (fun x _ =>
    continuous_const.mul ((continuous_apply x).pow 2))
  let s := {Z : V → ℝ | ∀ x y, x < y → Z x + 1 ≤ Z y} ∩ {Z | energy Z ≤ energy R}
  let bound := fun x => energy R / p x + 1
  have box : s ⊆ Set.Icc (fun x => -bound x) bound := by
    intro Z hz
    have le (x : V) : (Z x)^2 ≤ energy R / p x := by
      rw [le_div_iff₀ (hp x),mul_comm]
      exact le_trans (single_le_sum (f := fun y => p y * (Z y)^2)
        (fun y _ => mul_nonneg (hp y).le (sq_nonneg _)) (mem_univ x)) hz.2
    constructor
    · intro x
      unfold bound
      linarith only [le x,sq_nonneg (Z x + 1/2)]
    intro x
    unfold bound
    linarith only [le x,sq_nonneg (Z x - 1/2)]
  have closed : IsClosed s := scores_closed.inter (isClosed_le cont continuous_const)
  have compact : IsCompact s := isCompact_Icc.of_isClosed_subset closed box
  obtain ⟨Y,hy,hmin⟩ := compact.exists_isMinOn ⟨R,rise,le_refl (energy R)⟩ cont.continuousOn
  have low (Z : V → ℝ) (hz : ∀ x y, x < y → Z x + 1 ≤ Z y) : energy Y ≤ energy Z := by
    by_cases e : energy Z ≤ energy R
    · exact isMinOn_iff.mp hmin Z ⟨hz,e⟩
    exact hy.2.trans (le_of_not_ge e)
  refine ⟨Y,⟨hy.1,low⟩,?_⟩
  rintro Z ⟨hz,optimal⟩
  let M := fun x => (Z x + Y x)/2
  have hm : energy Y ≤ energy M := by
    apply low
    intro x y xy
    unfold M
    linarith only [hz x y xy,hy.1 x y xy]
  have hZ : energy Z ≤ energy Y := optimal Y hy.1
  have identity : (∑ x, p x * (Z x - Y x)^2) =
      2 * energy Z + 2 * energy Y - 4 * energy M := by
    unfold energy M
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  funext x
  by_contra ne
  have pos : 0 < p x * (Z x - Y x)^2 := mul_pos (hp x) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  have le := single_le_sum (f := fun y => p y * (Z y - Y y)^2)
    (fun y _ => mul_nonneg (hp y).le (sq_nonneg _)) (mem_univ x)
  linarith only [hm,hZ,identity,pos,le]

#print axioms minimum_score
end
end Bands
