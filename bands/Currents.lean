import LiftedFlow

namespace Bands
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]
variable (m : ℕ) (p d : V → ℝ) (g : V → V → ℝ)

theorem v_out (hd : ∀ x, (m:ℝ) < 4*d x) (x : V) (i : Fin (m+1)) :
    outgoing (vert m p d) (x,i) = p x * vertical m (d x) (i.val+1) := by
  unfold outgoing
  by_cases hi : i.val+1 < m+1
  · let y : V × Fin (m+1) := (x,⟨i.val+1,hi⟩)
    rw [sum_eq_single y]
    · simp [y,vert]
    · intro b _ ne
      unfold vert
      split
      · rename_i h
        exact (ne (Prod.ext h.1 (Fin.ext h.2))).elim
      rfl
    · simp
  have eq : i.val+1 = m+1 := by omega
  simp [vert,eq,vertical_end (hd x)]

theorem v_in (x : V) (i : Fin (m+1)) :
    incoming (vert m p d) (x,i) = p x * vertical m (d x) i.val := by
  unfold incoming
  by_cases hi : 0 < i.val
  · let y : V × Fin (m+1) := (x,⟨i.val-1,by omega⟩)
    rw [sum_eq_single y]
    · simp [y,vert,show i.val-1+1=i.val by omega]
    · intro b _ ne
      unfold vert
      split
      · rename_i h
        have e : i.val = b.2.val+1 := h.2
        exact (ne (Prod.ext h.1.symm (Fin.ext (show b.2.val = i.val-1 by omega)))).elim
      rfl
    · simp
  simp [vert,show i.val=0 by omega,vertical_start]

theorem h_out (x : V) (i : Fin (m+1)) :
    outgoing (horiz m d g) (x,i) = outgoing g x * r m (d x) i.val := by
  rw [outgoing,Fintype.sum_prod_type]
  simp [horiz,outgoing,sum_mul]

theorem h_in (x : V) (i : Fin (m+1)) :
    incoming (horiz m d g) (x,i) = ∑ y, g y x * r m (d y) i.val := by
  rw [incoming,Fintype.sum_prod_type]
  simp [horiz]

def change (x : V) (i : Fin (m+1)) :=
  ∑ y, g y x * (r m (d y) i.val - r m (d x) i.val)

theorem actual_balance (hd : ∀ x, (m:ℝ) < 4*d x) (x : V) (i : Fin (m+1)) (Y : ℝ)
    (a : incoming g x = p x * (d x + Y/2))
    (b : outgoing g x = p x * (d x - Y/2)) :
    incoming (lifted m p d g) (x,i) =
      p x * (1 + (Y+c m i.val)*r m (d x) i.val/2) + change m d g x i ∧
    outgoing (lifted m p d g) (x,i) =
      p x * (1 - (Y+c m i.val)*r m (d x) i.val/2) := by
  have h := balance (hd x) (show i.val ≤ m by omega) Y
  have hin : incoming (lifted m p d g) (x,i) =
      incoming (horiz m d g) (x,i) + incoming (vert m p d) (x,i) := by
    simp only [incoming,lifted,sum_add_distrib]
  have hout : outgoing (lifted m p d g) (x,i) =
      outgoing (horiz m d g) (x,i) + outgoing (vert m p d) (x,i) := by
    simp only [outgoing,lifted,sum_add_distrib]
  have err : change m d g x i = incoming (horiz m d g) (x,i) - incoming g x * r m (d x) i.val := by
    rw [h_in]
    simp only [change,incoming,mul_sub,sum_sub_distrib,sum_mul]
  rw [hin,hout,v_in,v_out m p d hd,h_out,err,a,b,← h.1,← h.2]
  constructor <;> ring

#print axioms v_out
#print axioms v_in
#print axioms h_out
#print axioms h_in
#print axioms actual_balance
end
end Bands
