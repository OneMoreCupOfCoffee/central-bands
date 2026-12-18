import CentralBands
import OrderedValues

/-!
A concentration comparison for ordered finite alphabets with arbitrary
weights satisfying the atom bound. The comparator uses consecutive
centered ranks. No additivity of the observed function is needed.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {k : ι → ℕ} {U : Type*} [LinearOrder U]

abbrev Word (k : ι → ℕ) := ∀ i, Fin (k i)

def rankSum (p : ∀ i, Fin (k i) → ℝ) (x : Word k) : ℝ :=
  ∑ i, (((x i).val : ℝ) - ∑ j, p i j * (j.val : ℝ))

theorem rank_center (p : ∀ i, Fin (k i) → ℝ) (pos : ∀ i x, 0 < p i x)
    (mass : ∀ i, (∑ x, p i x) = 1) (h : ℕ) :
    center p pos h = univ.filter (fun x : Word k => window 0 h (rankSum p x)) := by
  have e (i : ι) := ordered_score (p i) _ (pos i) (mass i)
    (score_rise (p i) (pos i)) (score_optimal (p i) (pos i))
  apply filter_congr
  intro x _
  simp only [rankSum,e]

theorem compression (L : ℝ) (hl : 1 ≤ L) (p : ∀ i, Fin (k i) → ℝ)
    (pos : ∀ i x, 0 < p i x) (mass : ∀ i, (∑ x, p i x) = 1)
    (atoms : ∀ i x, 1 ≤ L*p i x)
    (big : cutoff L ≤ (activeCount (fun i => Fin (k i)) : ℝ))
    (F : Word k → U) (hF : StrictMono F) (t : Finset U) :
    (∑ x ∈ univ.filter (fun x => F x ∈ t), ∏ i, p i (x i)) ≤
       (1+cutoff L/(activeCount (fun i => Fin (k i)) : ℝ)) *
        ∑ x ∈ univ.filter (fun x : Word k => window 0 t.card (rankSum p x)), ∏ i, p i (x i) := by
  rcases t.eq_empty_or_nonempty with eq|ne
  · subst t
    simp [window]
    refine mul_nonneg (add_nonneg zero_le_one (div_nonneg (cutoff_pos hl).le (Nat.cast_nonneg _))) ?_
    exact sum_nonneg (fun x _ => prod_nonneg fun i _ => (pos _ _).le)
  have h := (weighted_central L hl p pos mass atoms big t.card (card_pos.mpr ne)).2 _
    (value_family F hF t)
  rw [rank_center p pos mass] at h
  exact h

#print axioms rank_center
#print axioms compression
end
end Bands
