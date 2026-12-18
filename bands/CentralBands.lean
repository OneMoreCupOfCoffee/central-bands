import Assembly
import Canonical

/-!
The quantitative central band theorem, simultaneous in the allowed
height. All orders, probabilities and heights are inputs. No local
optimality, flow, distributional estimates, or common alphabet
assumption occurs in the hypotheses of weighted_central.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

def cutoff (L : ℝ) := 32*L*overhead (capacity L)

theorem cutoff_pos {L : ℝ} (hl : 1 ≤ L) : 0 < cutoff L := by
  have h := overhead_pos (capacity_ge hl)
  unfold cutoff
  exact mul_pos (by linarith) h

namespace Factor
variable {ι : Type} [Fintype ι] (f : ι → Factor) {h : ℕ}

theorem at_scale (L : ℝ) (hl : 1 ≤ L) (hp : ∀ i x, 1 ≤ L*(f i).p x)
    (big : 2*overhead (capacity L) ≤ scale f)
    (hh : 0 < h) (s : Finset (Pt f)) (hs : family s h) :
    (∑ x ∈ s, prob f x) ≤
      (1 + 2*overhead (capacity L)/scale f)*band (prob f) (value f) 0 h := by
  have hR : 1 ≤ scale f := by
    linarith [capacity_ge hl,overhead_large (capacity_ge hl)]
  obtain ⟨G,q⟩ := regular_product f L hl hp hR
  cases h with
  | zero => omega
  | succ m => exact q.uniform big s hs

theorem by_active (L : ℝ) (hl : 1 ≤ L) (hp : ∀ i x, 1 ≤ L*(f i).p x)
    (big : cutoff L ≤ ((active f).card:ℝ))
    (hh : 0 < h) (s : Finset (Pt f)) (hs : family s h) :
    (∑ x ∈ s, prob f x) ≤
      (1 + cutoff L/((active f).card:ℝ))*band (prob f) (value f) 0 h := by
  have lo := active_bound f L hl hp
  have a := overhead_pos (capacity_ge hl)
  have n : 0 < ((active f).card:ℝ) := (cutoff_pos hl).trans_le big
  have scale_ge : 2*overhead (capacity L) ≤ scale f := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*L by linarith)
    unfold cutoff at big
    linarith only [lo,big]
  have r : 0 < scale f := lt_of_lt_of_le (by positivity) scale_ge
  apply (at_scale f L hl hp scale_ge hh s hs).trans
  apply mul_le_mul_of_nonneg_right
  · apply add_le_add le_rfl
    rw [div_le_div_iff₀ r n]
    unfold cutoff
    linarith only [mul_le_mul_of_nonneg_left lo a.le]
  exact sum_nonneg fun x _ => mul_nonneg (step_nonneg _)
    (prod_nonneg fun i _ => ((f i).pos _).le)

#print axioms at_scale
#print axioms by_active
end Factor

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, PartialOrder (X i)]

def activeCount (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, PartialOrder (X i)] : ℕ :=
  (univ.filter (fun i => ∃ x y : X i, x < y)).card

def center (p : ∀ i, X i → ℝ) (pos : ∀ i x, 0 < p i x) (h : ℕ) :
    Finset (∀ i, X i) :=
  univ.filter (fun x => window 0 h (∑ i, score (p i) (pos i) (x i)))

theorem center_family (p : ∀ i, X i → ℝ) (pos : ∀ i x, 0 < p i x)
    (h : ℕ) (hh : 0 < h) : family (center p pos h) h := by
  cases h with
  | zero => omega
  | succ m =>
    exact window_family m 0 (fun x : ∀ i, X i => ∑ i, score (p i) (pos i) (x i))
      (product_rise (X := X) (fun i => score (p i) (pos i)) (fun i => score_rise (p i) (pos i)))

theorem band_read (p : ∀ i, X i → ℝ) (pos : ∀ i x, 0 < p i x) (h : ℕ) :
    (∑ x ∈ center p pos h, ∏ i, p i (x i)) =
      band (fun x : ∀ i, X i => ∏ i, p i (x i))
        (fun x => ∑ i, score (p i) (pos i) (x i)) 0 h := by
  simp only [center,sum_filter,band,step,ite_mul,one_mul,zero_mul]

#print axioms band_read

/-- The same cutoff and coefficient work for all products and all h.
A factor is active exactly when it contains a strict comparison. -/
theorem weighted_central (L : ℝ) (hl : 1 ≤ L)
    (p : ∀ i, X i → ℝ) (pos : ∀ i x, 0 < p i x) (mass : ∀ i, (∑ x, p i x) = 1)
    (atoms : ∀ i x, 1 ≤ L*p i x) (big : cutoff L ≤ (activeCount X : ℝ))
    (h : ℕ) (hh : 0 < h) :
    family (center p pos h) h ∧
      ∀ s : Finset (∀ i, X i), family s h →
        (∑ x ∈ s, ∏ i, p i (x i)) ≤
          (1+cutoff L/(activeCount X : ℝ)) * ∑ x ∈ center p pos h, ∏ i, p i (x i) := by
  refine ⟨center_family p pos h hh,?_⟩
  intro s hs
  refine le_trans ?_ (le_of_eq (congrArg ((1+cutoff L/(activeCount X : ℝ))*·) (band_read p pos h).symm)) 
  let f := fun i => canonical (p i) (pos i) (mass i)
  have a : ∀ i x, 1 ≤ L*(f i).p x := atoms
  have b : cutoff L ≤ ((Factor.active f).card:ℝ) := big
  have result := Factor.by_active f L hl a b hh s hs
  unfold Factor.prob Factor.value at result
  exact result

#print axioms cutoff_pos
#print axioms center_family
#print axioms weighted_central
end
end Bands
