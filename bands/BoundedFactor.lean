import Factor

/-!
Uniform estimates under a lower bound on every atom of a factor.
The least-square property follows from the given tight flow. Centered
principal ideal sizes give a bounded comparison score.
-/
namespace Bands.Factor
open Finset
open scoped Classical
noncomputable section
variable (q : Factor)

/-- The converse to the existence of tight flow for a minimizing score.
The extra term also gives uniqueness when all atoms have positive mass. -/
theorem energy_fit (Z : q.X → ℝ) (rise : ∀ x y, x < y → Z x + 1 ≤ Z y) :
    q.energy + (∑ x, q.p x * (Z x - q.Y x)^2) ≤ ∑ x, q.p x * Z x ^ 2 := by
  have pair : 0 ≤ ∑ x, (Z x - q.Y x) * (incoming q.g x - outgoing q.g x) := by
    rw [gain q.g (fun x => Z x - q.Y x)]
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    by_cases hz : q.g x y = 0
    · simp [hz]
    refine mul_nonneg ?_ (q.nn x y)
    linarith only [rise x y (q.up x y hz),q.jump x y hz]
  have eq : (∑ x, q.p x * Z x ^ 2) = q.energy + (∑ x, q.p x * (Z x - q.Y x)^2) +
      2 * ∑ x, (Z x - q.Y x) * (incoming q.g x - outgoing q.g x) := by
    unfold energy
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [q.hin,q.hout]
    ring
  linarith only [eq,pair]

theorem card_le_atoms (L : ℝ) (hp : ∀ x, 1 ≤ L*q.p x) :
    (Fintype.card q.X : ℝ) ≤ L := by
  have le := sum_le_sum (s:=univ) (fun x _ => hp x)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,q.mass] using le

variable (L : ℝ) (hL : 1 ≤ L) (hp : ∀ x, 1 ≤ L*q.p x)
include hp

theorem ideal_rise :
    ∃ Z : q.X → ℝ, (∀ x y, x < y → Z x + 1 ≤ Z y) ∧ ∀ x, Z x ^ 2 ≤ (L-1)^2/4 := by
  let I := fun x : q.X => univ.filter (fun z => z ≤ x)
  refine ⟨fun x => ((I x).card:ℝ) - (L+1)/2,?_,?_⟩
  · intro x y lt
    have sub : I x ⊂ I y := by
      constructor
      · intro z hz
        exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hz).2).trans lt.le⟩
      intro reverse
      have hy : y ∈ I y := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
      exact lt.not_ge (mem_filter.mp (reverse hy)).2
    have le : ((I x).card:ℝ) + 1 ≤ ((I y).card:ℝ) := by
      exact_mod_cast (show (I x).card + 1 ≤ (I y).card from card_lt_card sub)
    linarith only [le]
  intro x
  have upper : ((I x).card:ℝ) ≤ L :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (q.card_le_atoms L hp)
  have lower : 1 ≤ ((I x).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (I x).card from card_pos.mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩)
  linarith only [mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)]

include hL

omit hL in
theorem energy_le_centered : q.energy ≤ (L-1)^2/4 := by
  obtain ⟨Z,rise,bound⟩ := q.ideal_rise L hp
  have nn : 0 ≤ ∑ x, q.p x * (Z x - q.Y x)^2 :=
    sum_nonneg fun x _ => mul_nonneg (q.pos x).le (sq_nonneg _)
  refine (le_add_of_nonneg_right nn).trans ((q.energy_fit Z rise).trans ?_)
  have le := sum_le_sum (s:=univ)
    (fun x _ => mul_le_mul_of_nonneg_left (bound x) (q.pos x).le)
  rwa [← sum_mul,q.mass,one_mul] at le

theorem energy_le_quarter : q.energy ≤ L^2/4 := by
  linarith only [hL,q.energy_le_centered L hp]

theorem energy_le_sq : q.energy ≤ L^2 := by
  linarith only [sq_nonneg L,q.energy_le_quarter L hL hp]

theorem D_le_product (x : q.X) : q.D x ≤ L*q.energy := by
  have term : q.p x * q.D x ≤ q.energy := by
    rw [← q.mean]
    exact single_le_sum (f:=fun y => q.p y * q.D y)
      (fun y _ => mul_nonneg (q.pos y).le (q.D_nonneg y)) (mem_univ x)
  refine (le_mul_of_one_le_left (q.D_nonneg x) (hp x)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left term (zero_le_one.trans hL)

theorem D_le_energy (x : q.X) : 8*q.D x ≤ (8*L)*q.energy := by
  linarith only [q.D_le_product L hL hp x]

theorem D_le_cube (x : q.X) : q.D x ≤ L^3 := by
  refine (q.D_le_product L hL hp x).trans ?_
  rw [show L^3 = L*L^2 by ring]
  exact mul_le_mul_of_nonneg_left (q.energy_le_sq L hL hp) (zero_le_one.trans hL)

theorem energy_lower (h : ∃ x y : q.X, x < y) : 1 ≤ 2*L*q.energy := by
  obtain ⟨x,y,lt⟩ := h
  have pair : q.p x * q.Y x ^ 2 + q.p y * q.Y y ^ 2 ≤ q.energy := by
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun v => q.p v * q.Y v ^ 2)
      (subset_univ ({x,y} : Finset q.X))
      (fun v _ _ => mul_nonneg (q.pos v).le (sq_nonneg _))
    simpa [lt.ne,energy] using le
  have bound : q.Y x ^ 2 + q.Y y ^ 2 ≤ L*q.energy := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pair (zero_le_one.trans hL))
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (hp x))
      (le_mul_of_one_le_left (sq_nonneg _) (hp y))
  have step : 1 ≤ (q.Y y - q.Y x)^2 := by nlinarith only [q.rise x y lt]
  linarith only [bound,step,sq_nonneg (q.Y x + q.Y y)]

#print axioms energy_fit
#print axioms card_le_atoms
#print axioms ideal_rise
#print axioms energy_le_centered
#print axioms energy_le_quarter
#print axioms energy_le_sq
#print axioms D_le_product
#print axioms D_le_energy
#print axioms D_le_cube
#print axioms energy_lower
end
end Bands.Factor
