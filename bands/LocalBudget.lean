import Regular
import Response

/-!
Uniform local inequalities. Using the same shift on incoming and
outgoing flow removes low-D exceptions from the divergence estimate.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

def price (K : ℝ) := (4/rate K) * A K

theorem price_pos {K : ℝ} (hK : 2 ≤ K) : 0 < price K :=
  mul_pos (div_pos (by norm_num) (rate_pos hK)) (A_pos hK)

theorem change_absorb {r₀ b K R : ℝ} (hR : 1 ≤ R) (hK : 2 ≤ K)
    (hb : 1 ≤ b) (decay : r₀ ≤ A K/R*Real.exp (-rate K*b)) :
    b * r₀ ≤ price K/R := by
  have ha : 0 ≤ A K/R := div_nonneg (A_pos hK).le (by linarith)
  have h := absorb (z := 0) ha (rate_pos hK) (by rw [abs_zero]; linarith : |(0:ℝ)| ≤ b)
  rw [abs_zero,mul_zero,zero_div,Real.exp_zero,mul_one,← mul_div_assoc] at h
  apply le_trans _ h
  exact (mul_le_mul_of_nonneg_left decay (show 0 ≤ b by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ha (Real.exp_pos _).le))

def bill (p D : ℝ) (K R : ℝ) := if D < 2*R then 0 else p - p * (price K/R)

theorem bill_le {p D K R : ℝ} (hp : 0 ≤ p) (hK : 2 ≤ K) (hR : 1 ≤ R) :
    p ≤ bill p D K R + price K/R * p + step (D < 2*R) * p := by
  unfold bill step
  split
  · have a := price_pos hK
    have b : 0 < R := by linarith
    linarith only [show 0 ≤ price K/R*p by positivity]
  exact le_of_eq (by ring)

namespace Regular
variable {V : Type} [PartialOrder V] [Fintype V] {m : ℕ} {R K : ℝ}
variable {p D Y : V → ℝ} {g : V → V → ℝ}

theorem floor_pos (q : Regular p D Y g R K) (hm : (m:ℝ) ≤ R) (x : V) :
    (m : ℝ) < 4*clipD D R x := by
  unfold clipD
  linarith only [hm,q.hR,le_max_right (D x) (2*R)]

theorem local_budget (q : Regular p D Y g R K) (hm : (m:ℝ) ≤ R) (x : V) (i : Fin (m+1)) :
    let f := lifted m p (clipD D R) g
    let z := total m Y
    step (middle z (x,i)) * outgoing f (x,i) ≤
      (1+1/R) * (step (middle z (x,i)) * p x) ∧
    defect f z (x,i) ≤ (price K/R) * (p x * Real.exp (-rate K * |z (x,i)|/2)) ∧
    bill (p x) (D x) K R ≤ max (incoming f (x,i)) (outgoing f (x,i)) := by
  let d := clipD D R
  let f := lifted m p d g
  let z := total m Y
  let u := z (x,i)
  let t := r m (d x) i.val
  have hR := q.hR
  have hp := q.pos x
  have hr : 0 < R := by linarith
  have hd := q.floor_pos hm
  have ht : 0 ≤ t := (r_pos (hd x) _).le
  have high (y : V) : d y ≤ K*R :=
    max_le (q.bound y) (mul_le_mul_of_nonneg_right q.hK hr.le)
  obtain ⟨b,hb,err,decay,cap⟩ := response p d g x i hR q.hK hm
    (fun _ => le_max_right _ _) high (fun _ _ e => clip_smooth R (q.osc _ _ e)) q.nn hp.le (q.cap x)
  let loss := p x * (d x - D x) * t
  have loss0 : 0 ≤ loss := mul_nonneg (mul_nonneg hp.le
    (sub_nonneg.mpr (le_max_left _ _))) ht
  have bal := clamp_balance p D d Y g hd x i (q.hin x) (q.hout x)
  change incoming f (x,i) = p x*(1+u*t/2) + change m d g x i - loss ∧
    outgoing f (x,i) = p x*(1-u*t/2) - loss at bal
  change t ≤ 1/R at cap
  refine ⟨?_,?_,?_⟩
  · change step (middle z (x,i)) * outgoing f (x,i) ≤ _
    rw [bal.2, mul_left_comm]
    by_cases mid : middle z (x,i)
    · have hu : -(1:ℝ)/2 ≤ u := mid.1
      have j : 1-u*t/2 ≤ 1+1/R := by
        linarith [mul_le_mul_of_nonneg_right hu ht]
      rw [step,ite_eq_left mid,one_mul,one_mul,mul_comm (1+1/R)]
      exact (sub_le_self _ loss0).trans (mul_le_mul_of_nonneg_left j hp.le)
    rw [step,ite_eq_right mid,zero_mul,zero_mul]
  · have net : |incoming f (x,i) - outgoing f (x,i) - p x*z (x,i)*t| ≤ p x*b*t := by
      rw [bal.1,bal.2]
      change |p x*(1+u*t/2) + change m d g x i - loss - (p x*(1-u*t/2)-loss) - p x*u*t| ≤ _
      convert err using 2
      ring
    apply le_trans (net_decay f z (x,i) hp.le hb ht net
      (div_nonneg (A_pos q.hK).le hr.le) (rate_pos q.hK) decay)
    unfold price
    exact le_of_eq (by ring)
  change bill (p x) (D x) K R ≤ max (incoming f (x,i)) (outgoing f (x,i))
  unfold bill
  split
  · apply le_trans _ (le_max_right _ _)
    exact sum_nonneg fun y _ => lifted_nn m p d g (fun j => (q.pos j).le) q.nn hd _ y
  rename_i good
  have el : loss = 0 := by
    have e : d x = D x := max_eq_left (le_of_not_gt good)
    simp only [loss,e,sub_self,mul_zero,zero_mul]
  rw [bal.1,bal.2,el,sub_zero,sub_zero]
  have a := mul_le_mul_of_nonneg_left (change_absorb hR q.hK hb decay) hp.le
  have l : -(p x*b*t) ≤ change m d g x i := (abs_le.mp err).1
  change p x * (b*t) ≤ _ at a
  have pr := mul_nonneg hp.le ht
  have cost := mul_nonneg hp.le (div_nonneg (price_pos q.hK).le hr.le)
  rcases le_total 0 u with h|h
  · exact le_trans (by linarith only [a,l,mul_nonneg h pr]) (le_max_left _ _)
  exact le_trans (by linarith only [cost,mul_nonpos_of_nonpos_of_nonneg h pr]) (le_max_right _ _)

#print axioms floor_pos
#print axioms local_budget
end Regular
#print axioms bill_le
#print axioms change_absorb
#print axioms price_pos
end
end Bands
