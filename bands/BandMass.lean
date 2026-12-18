import Regular
import BandSum
import Mathlib.Data.Finset.Max

/-!
The scale of the denominator required to absorb the exceptional set.
This uses the weighted band bound at a second (broad) length scale.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

theorem broad {R : ℝ} (hR : 1 ≤ R) : bandCost (1/R) ≤ 6*R := by
  have r : 0 < R := by linarith
  let a := (1/R)/2
  have h : 0 < a := by unfold a; positivity
  have pos : 0 < 1-Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have le := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at le
  unfold bandCost
  rw [neg_div]
  refine le_trans (b := 2 + 4*R) ?_ (by linarith)
  rw [div_le_iff₀ pos]
  have g : R*a = 1/2 := by unfold a; field_simp
  linarith only [mul_le_mul_of_nonneg_left le r.le,
    congrArg (fun t => t * Real.exp (-a)) g]

variable {V : Type} [Fintype V] {m : ℕ}

def band (p Y : V → ℝ) (u : ℝ) (h : ℕ) := ∑ x, step (window u h (Y x)) * p x

theorem central (m : ℕ) (Y p : V → ℝ) :
    (∑ x : V × Fin (m+1), step (middle (total m Y) x) * p x.1) = band p Y 0 (m+1) := by
  simpa only [sub_zero,band] using tiling m 0 Y p

variable [PartialOrder V] {p D Y : V → ℝ} {g : V → V → ℝ} {R K W : ℝ}

def ceiling (p : V → ℝ) (h : ℕ) (W : ℝ) := ∀ s, family s h → (∑ x ∈ s, p x) ≤ W

theorem optimal_family (p : V → ℝ) (h : ℕ) :
    ∃ s, family s h ∧ ceiling p h (∑ x ∈ s, p x) := by
  let T := (univ : Finset V).powerset.filter fun s => family s h
  have ne : T.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro a sub _
    rw [subset_empty.mp sub,card_empty]
    exact Nat.zero_le _
  obtain ⟨s,hs,e⟩ := exists_max_image T (fun s => ∑ x ∈ s, p x) ne
  exact ⟨s,(mem_filter.mp hs).2,fun t ht => e t (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),ht⟩)⟩

namespace Regular

theorem band_bound (q : Regular p D Y g R K) (hw : ceiling p (m+1) W) (u : ℝ) :
    band p Y u (m+1) ≤ W := by
  have h := hw _ (window_family m u Y q.rise)
  simpa only [sum_filter,band,step,ite_mul,one_mul,zero_mul] using h

theorem band_floor (q : Regular p D Y g R K) (hw : ceiling p (m+1) W) (wn : 0 ≤ W) :
    1 ≤ 6*Real.exp K*R*W := by
  have hr : 0 < R := by linarith [q.hR]
  have one (u : ℝ) : (∑ x, step (middle (fun v => Y v - u) x) * p x) ≤ W := by
    refine le_trans (b := band p Y u (m+1)) ?_ (q.band_bound hw u)
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_right _ (q.pos x).le
    by_cases ht : middle (fun v => Y v - u) x
    · have hh : window u (m+1) (Y x) := by
        unfold middle at ht
        unfold window
        rw [Nat.cast_add,Nat.cast_one]
        have := Nat.cast_nonneg (α := ℝ) m
        constructor <;> linarith [ht.1,ht.2]
      rw [step,step,ite_eq_left ht,ite_eq_left hh]
    rw [step,ite_eq_right ht]
    exact step_nonneg _
  have top := (band_sum p Y W (1/R) (fun x => (q.pos x).le) (by positivity) wn one).trans
    (mul_le_mul_of_nonneg_right (broad q.hR) wn)
  have base : Real.exp (-K) ≤ 6*R*W := by
    refine le_trans ?_ top
    have eq : Real.exp (-K) = ∑ x, p x * Real.exp (-K) := by
      rw [← sum_mul,q.mass,one_mul]
    rw [eq]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (q.pos x).le
    rw [neg_mul,neg_div,neg_le_neg_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
        div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith [q.magnitude x,q.bound x]
  have h := mul_le_mul_of_nonneg_left base (Real.exp_pos K).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith only [h]

theorem rare_bound (q : Regular p D Y g R K) (hw : ceiling p (m+1) W) (wn : 0 ≤ W) :
    (∑ x, step (D x < 2*R) * p x) ≤ (6*Real.exp K*K^2/R)*W := by
  have hr : 0 < R := by linarith [q.hR]
  apply q.rare.trans
  have h := mul_le_mul_of_nonneg_left (q.band_floor hw wn) (sq_nonneg K)
  field_simp
  linarith only [h]

#print axioms band_bound
#print axioms band_floor
#print axioms rare_bound
end Regular
#print axioms optimal_family
#print axioms central
#print axioms broad
end
end Bands
