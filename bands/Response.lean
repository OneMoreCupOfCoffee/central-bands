import Leakage

/-!
A finite perturbation bound independent of the number of levels.
At level i, use the coordinate t = i(m-i)/R. The relative error grows
at most linearly in t, while the multiplier decays exponentially in t.
-/
namespace Bands
open Finset
noncomputable section

def amplitude (K : ℝ) := 2*K^2*Real.exp (2*K)
def A (K : ℝ) := Real.exp (1 / (2*(K+1)))
def rate (K : ℝ) := 1 / (2*(K+1)) / amplitude K
def bend (m i : ℕ) (R : ℝ) := (i:ℝ) * ((m-i : ℕ) : ℝ) / R

variable {m i : ℕ} {R K d e : ℝ}

theorem amplitude_ge (hK : 2 ≤ K) : 1 ≤ amplitude K := by
  have hk : 1 ≤ 2*K^2 := by nlinarith only [hK]
  exact one_le_mul_of_one_le_of_one_le hk
    (Real.one_le_exp_iff.mpr (by linarith only [hK]))

theorem A_pos (hK : 2 ≤ K) : 0 < A K :=
  lt_of_lt_of_le zero_lt_one (Real.one_le_exp_iff.mpr (by
    have : 0 < K := by linarith
    positivity))

theorem rate_pos (hK : 2 ≤ K) : 0 < rate K := by
  have hk : 0 < K := by linarith only [hK]
  unfold rate amplitude
  positivity

theorem bend_bounds (hR : 1 ≤ R) (hm : (m:ℝ) ≤ R) (hi : i ≤ m) :
    0 ≤ bend m i R ∧ bend m i R ≤ R := by
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  unfold bend
  refine ⟨by positivity,(div_le_iff₀ rp).mpr ?_⟩
  exact mul_le_mul ((Nat.cast_le.mpr hi).trans hm)
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hm) (Nat.cast_nonneg _) rp.le

theorem base_factor (hR : 1 ≤ R) (hm : (m:ℝ) ≤ R) (hd : 2*R ≤ d) :
    R ≤ factor m d 0 := by
  unfold factor c
  simp only [Nat.cast_zero]
  linarith only [hR,hm,hd]

theorem compare_bend (hR : 1 ≤ R) (hK : 2 ≤ K) (hm : (m:ℝ) ≤ R) (hi : i ≤ m)
    (hd : 2*R ≤ d) (he : 2*R ≤ e) (diff : |e-d| ≤ K) :
    r m e i ≤ Real.exp (K*(1+bend m i R)/R) * r m d i := by
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ok : (m:ℝ) < 4*d := by linarith only [hm,hd,hR]
  refine (r_compare rp (base_factor hR hm hd) (base_factor hR hm he) hi).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (r_pos ok _).le
  calc
    _ ≤ K/R + (i:ℝ) * ((m-i : ℕ) : ℝ) * K / (2*R^2) := by gcongr
    _ ≤ K*(1+bend m i R)/R := by
      have hk : 0 < K := by linarith only [hK]
      unfold bend
      field_simp
      nlinarith only [show 0 ≤ (i:ℝ) * ((m-i : ℕ) : ℝ) by positivity]

theorem exp_increment {t z : ℝ} (ht : 0 ≤ t) (hz : t ≤ z) :
    Real.exp t - 1 ≤ t * Real.exp z := by
  have a := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg t) (Real.exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) ht)
  linarith only [a]

theorem compare_abs (hR : 1 ≤ R) (hK : 2 ≤ K) (hm : (m:ℝ) ≤ R) (hi : i ≤ m)
    (hd : 2*R ≤ d) (he : 2*R ≤ e) (diff : |e-d| ≤ K) :
    |r m e i - r m d i| ≤ (K*(1+bend m i R)/R * Real.exp (2*K)) * r m d i := by
  let t := K*(1+bend m i R)/R
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have kp : 0 < K := by linarith only [hK]
  obtain ⟨nn,cap⟩ := bend_bounds hR hm hi
  have t0 : 0 ≤ t := by unfold t; positivity
  have t2 : t ≤ 2*K := by
    apply (div_le_iff₀ rp).mpr
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hR cap) kp.le]
  have dp := (r_pos (show (m:ℝ) < 4*d by linarith only [hm,hR,hd]) i).le
  have ep := (r_pos (show (m:ℝ) < 4*e by linarith only [hm,hR,he]) i).le
  have inc := exp_increment t0 t2
  rcases le_total (r m d i) (r m e i) with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    have aux : r m e i ≤ Real.exp t * r m d i := compare_bend hR hK hm hi hd he diff
    exact le_trans (by linarith only [aux] :
      r m e i - r m d i ≤ (Real.exp t - 1)*r m d i) (mul_le_mul_of_nonneg_right inc dp)
  · rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub]
    rw [abs_sub_comm] at diff
    have aux : r m d i ≤ Real.exp t * r m e i := compare_bend hR hK hm hi he hd diff
    refine le_trans ?_ (mul_le_mul inc le ep (by positivity))
    linarith only [aux]

def allowance (m i : ℕ) (R K : ℝ) := amplitude K * (1 + bend m i R)

theorem allowance_ge (hR : 1 ≤ R) (hK : 2 ≤ K) (hm : (m:ℝ) ≤ R) (hi : i ≤ m) :
    1 ≤ allowance m i R K :=
  one_le_mul_of_one_le_of_one_le (amplitude_ge hK)
    (le_add_of_nonneg_right (bend_bounds hR hm hi).1)

theorem response_decay (hR : 1 ≤ R) (hK : 2 ≤ K) (hm : (m:ℝ) ≤ R) (hi : i ≤ m)
    (hd : 2*R ≤ d) (cap : d ≤ K*R) :
    r m d i ≤ (A K/R)*Real.exp (-(rate K)*allowance m i R K) := by
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have kp : 0 < K := by linarith only [hK]
  have ok : (m:ℝ) < 4*d := by linarith only [hm,hd,hR]
  have ap : 0 < amplitude K := zero_lt_one.trans_le (amplitude_ge hK)
  have bot : R ≤ factor m d m := (base_factor hR hm hd).trans (factor_mono m d (Nat.zero_le m))
  have top : factor m d m ≤ (K+1)*R := by
    unfold factor c
    linarith only [hm,cap,hR]
  have eq : A K * Real.exp (-(rate K)*allowance m i R K) =
      Real.exp (-(bend m i R / (2*(K+1)))) := by
    unfold A rate allowance
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [div_mul_eq_mul_div,eq]
  refine le_trans (r_decay ok hi) ?_
  refine le_trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (factor_pos ok m).le)
    (div_le_div_of_nonneg_left (Real.exp_pos _).le rp bot)
  apply neg_le_neg
  unfold bend
  rw [div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by have := factor_pos ok m; positivity)
  linarith only [top]

variable {V : Type} [Fintype V]

theorem response_change (μ d : V → ℝ) (g : V → V → ℝ) (x : V) (i : Fin (m+1))
    (hR : 1 ≤ R) (hK : 2 ≤ K) (hm : (m:ℝ) ≤ R) (lo : ∀ y, 2*R ≤ d y)
    (smooth : ∀ u v, g u v ≠ 0 → |d u - d v| ≤ K)
    (hg : ∀ u v, 0 ≤ g u v) (cap : incoming g x ≤ μ x*(2*K*R)) :
    |change m d g x i| ≤ μ x*allowance m i.val R K*r m (d x) i.val := by
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have kp : 0 < K := by linarith only [hK]
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  have nn := (bend_bounds hR hm hi).1
  have pos := r_pos (show (m:ℝ) < 4*d x by linarith only [hm,hR,lo x]) i.val
  let a := (K*(1+bend m i.val R)/R * Real.exp (2*K)) * r m (d x) i.val
  have ap : 0 ≤ a := by unfold a; positivity
  unfold change
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, g y x * a := by
      refine sum_le_sum fun y _ => ?_
      by_cases hz : g y x = 0
      · simp only [hz,zero_mul,abs_zero,le_refl]
      rw [abs_mul,abs_of_nonneg (hg y x)]
      exact mul_le_mul_of_nonneg_left
        (compare_abs hR hK hm hi (lo x) (lo y) (smooth y x hz)) (hg y x)
    _ ≤ μ x * (2*K*R) * a := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right cap ap
    _ = _ := by
      unfold a allowance amplitude
      field_simp

/-- One parameter controls both the absolute incoming error relative
to the multiplier, and the exponential decay of that multiplier. -/
theorem response (μ d : V → ℝ) (g : V → V → ℝ) (x : V) (i : Fin (m+1))
    (hR : 1 ≤ R) (hK : 2 ≤ K) (hm : (m:ℝ) ≤ R)
    (lo : ∀ y, 2*R ≤ d y) (hi : ∀ y, d y ≤ K*R)
    (smooth : ∀ u v, g u v ≠ 0 → |d u - d v| ≤ K)
    (hg : ∀ u v, 0 ≤ g u v) (_hμ : 0 ≤ μ x) (cap : incoming g x ≤ μ x*(2*K*R)) :
    ∃ b : ℝ, 1 ≤ b ∧
      |change m d g x i| ≤ μ x*b*r m (d x) i.val ∧
      r m (d x) i.val ≤ (A K/R)*Real.exp (-(rate K)*b) ∧
      r m (d x) i.val ≤ 1/R := by
  have le : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  have ok : (m:ℝ) < 4*d x := by linarith only [lo x,hR,hm]
  exact ⟨allowance m i.val R K,allowance_ge hR hK hm le,
    response_change μ d g x i hR hK hm lo smooth hg cap,
    response_decay hR hK hm le (lo x) (hi x),
    (r_le ok le).trans (one_div_le_one_div_of_le (by linarith only [hR]) (by linarith only [hR,lo x]))⟩

#print axioms allowance_ge
#print axioms response_decay
#print axioms response_change
#print axioms response
#print axioms amplitude_ge
#print axioms A_pos
#print axioms rate_pos
#print axioms bend_bounds
#print axioms base_factor
#print axioms compare_bend
#print axioms exp_increment
#print axioms compare_abs
end
end Bands
