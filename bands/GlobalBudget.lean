import BandMass
import LocalBudget

/-!
Comparison for all heights on a single order with an upward flow,
uniform oscillation and a sufficiently small low-current set.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

def overhead (K : ℝ) := 1 + price K * bandCost (rate K) + price K +
  6*Real.exp K*K^2 + 4*K

theorem overhead_large {K : ℝ} (hk : 2 ≤ K) : 4*K ≤ overhead K := by
  have a := price_pos hk
  have b := bandCost_nonneg (rate_pos hk)
  unfold overhead
  exact le_add_of_nonneg_left (by positivity)

theorem overhead_pos {K : ℝ} (hk : 2 ≤ K) : 0 < overhead K :=
  lt_of_lt_of_le (by linarith) (overhead_large hk)

namespace Regular
variable {V : Type} [PartialOrder V] [Fintype V] {m : ℕ} {R K W : ℝ}
    {p D Y : V → ℝ} {g : V → V → ℝ}

theorem charged (q : Regular p D Y g R K) (hm : (m:ℝ) ≤ R)
    (hw : ceiling p (m+1) W) (wn : 0 ≤ W) (s : Finset V) (hs : family s (m+1)) :
    (∑ x ∈ s, bill (p x) (D x) K R) ≤ (1+1/R)*band p Y 0 (m+1) +
      (price K/R)*(bandCost (rate K)*W) := by
  let d := clipD D R
  let f := lifted m p d g
  let z := total m Y
  have ht := lifted_step m p d g Y q.up q.jump
  have nn := lifted_nn m p d g (fun x => (q.pos x).le) q.nn (q.floor_pos hm)
  have bound := family_bound s hs (fun x => bill (p x) (D x) K R) f z nn
    (fun x y e => (ht x y e).1) (fun x y e => (ht x y e).2)
  have zero : ∀ x : V × Fin (m+1),
      max (bill (p x.1) (D x.1) K R - max (incoming f x) (outgoing f x)) 0 = 0 :=
    fun x => max_eq_right (sub_nonpos.mpr (q.local_budget hm x.1 x.2).2.2)
  simp only [zero,sum_const_zero,add_zero] at bound
  refine bound.trans (add_le_add ?_ ?_)
  · rw [← central, mul_sum]
    exact sum_le_sum fun x _ => (q.local_budget hm x.1 x.2).1
  have units (u : ℝ) :
      (∑ x : V × Fin (m+1), step (middle (fun v => z v - u) x) * p x.1) ≤ W := by
    unfold z
    rw [tiling]
    exact q.band_bound hw u
  have sumE := band_sum (fun x : V × Fin (m+1) => p x.1) z W (rate K)
    (fun x => (q.pos x.1).le) (rate_pos q.hK) wn units
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sumE
    (div_nonneg (price_pos q.hK).le (by linarith [q.hR])))
  rw [mul_sum]
  exact sum_le_sum fun x _ => (q.local_budget hm x.1 x.2).2.1

theorem small_height (q : Regular p D Y g R K) (hm : (m:ℝ) ≤ R)
    (s : Finset V) (hs : family s (m+1)) (hw : ceiling p (m+1) (∑ x ∈ s, p x)) :
    (∑ x ∈ s, p x) ≤ band p Y 0 (m+1) + overhead K/R * (∑ x ∈ s, p x) := by
  let W := ∑ x ∈ s, p x
  have wn : 0 ≤ W := sum_nonneg fun x _ => (q.pos x).le
  have h := sum_le_sum (s := s) fun x _ => bill_le (D := D x) (q.pos x).le q.hK q.hR
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have rare : (∑ x ∈ s, step (D x < 2*R) * p x) ≤ (6*Real.exp K*K^2/R)*W := by
    apply le_trans _ (q.rare_bound hw wn)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun x _ _ => mul_nonneg (step_nonneg _) (q.pos x).le)
  have hR : 0 < R := by linarith [q.hR]
  have small := mul_le_mul_of_nonneg_left (q.band_bound hw 0) (by positivity : 0 ≤ 1/R)
  have pot : 0 ≤ (4*K/R)*W := mul_nonneg (div_nonneg (by linarith [q.hK]) hR.le) wn
  apply h.trans
  apply le_trans (add_le_add (add_le_add (q.charged hm hw wn s hs) le_rfl) rare)
  unfold overhead
  simp only [W,add_div,mul_div_assoc] at pot ⊢
  simp only [div_eq_mul_inv] at small pot ⊢
  linarith only [small,pot]

theorem all_heights (q : Regular p D Y g R K) (s : Finset V) (hs : family s (m+1))
    (hw : ceiling p (m+1) (∑ x ∈ s, p x)) :
    (∑ x ∈ s, p x) ≤ band p Y 0 (m+1) + overhead K/R * (∑ x ∈ s, p x) := by
  rcases le_total (m:ℝ) R with h|h
  · exact q.small_height h s hs hw
  have wn := q.hR
  have t : (∑ x ∈ s, p x) ≤ 1 := le_trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun x _ _ => (q.pos x).le)) q.mass.le
  have a : 0 ≤ (∑ x ∈ s, p x) := sum_nonneg fun x _ => (q.pos x).le
  have b : 0 ≤ band p Y 0 (m+1) :=
    sum_nonneg fun x _ => mul_nonneg (step_nonneg _) (q.pos x).le
  have x := mul_le_mul_of_nonneg_right (q.large_height h) a
  have y := mul_le_mul_of_nonneg_left t b
  have j := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (overhead_large q.hK) (by linarith : 0 ≤ R)) a
  unfold band at y ⊢
  linarith only [x,y,j]

theorem uniform (q : Regular p D Y g R K) (scale : 2*overhead K ≤ R)
    (s : Finset V) (hs : family s (m+1)) :
    (∑ x ∈ s, p x) ≤ (1+2*overhead K/R)*band p Y 0 (m+1) := by
  obtain ⟨t,ht,hw⟩ := optimal_family p (m+1)
  have r : 0 < R := by linarith [q.hR]
  have upper := q.all_heights t ht hw
  have b := q.band_bound hw 0
  have half : overhead K/R ≤ 1/2 := by rw [div_le_iff₀ r]; linarith
  have gap := mul_nonneg (sub_nonneg.mpr half) (sub_nonneg.mpr b)
  apply (hw s hs).trans
  rw [mul_div_assoc]
  linarith only [gap,upper]

#print axioms charged
#print axioms small_height
#print axioms all_heights
#print axioms uniform
end Regular
#print axioms overhead_large
#print axioms overhead_pos
end
end Bands
