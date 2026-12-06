import OMAStatements.S_mo_404051
import Mathlib

open OMA.S_mo_404051
namespace HeisEstimate
private def xb (z : ℤ) : List Letter := List.replicate z.natAbs (if z < 0 then .X else .x)
private def yb (z : ℤ) : List Letter := List.replicate z.natAbs (if z < 0 then .Y else .y)
private theorem blocks (n : ℕ) (p : H) :
    (List.replicate n Letter.x).foldr step p = ⟨p.a+n,p.b,p.c+n*p.b⟩ ∧
    (List.replicate n Letter.X).foldr step p = ⟨p.a-n,p.b,p.c-n*p.b⟩ ∧
    (List.replicate n Letter.y).foldr step p = ⟨p.a,p.b+n,p.c⟩ ∧
    (List.replicate n Letter.Y).foldr step p = ⟨p.a,p.b-n,p.c⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨h,i,j,k⟩
    simp [List.replicate_succ, h,i,j,k,step, add_mul, sub_eq_add_neg, add_assoc]
    exact ⟨⟨add_comm _ _, add_comm _ _⟩, add_comm _ _⟩
private theorem fx (z : ℤ) (p : H) : (xb z).foldr step p = ⟨p.a+z,p.b,p.c+z*p.b⟩ := by
  by_cases h : z < 0
  · simp only [xb,if_pos h,(blocks z.natAbs p).2.1,Int.natCast_natAbs,abs_of_neg h,neg_mul,sub_neg_eq_add]
  · simp only [xb,if_neg h,(blocks z.natAbs p).1,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]
private theorem fy (z : ℤ) (p : H) : (yb z).foldr step p = ⟨p.a,p.b+z,p.c⟩ := by
  by_cases h : z < 0
  · simp only [yb,if_pos h,(blocks z.natAbs p).2.2.2,Int.natCast_natAbs,abs_of_neg h,sub_neg_eq_add]
  · simp only [yb,if_neg h,(blocks z.natAbs p).2.2.1,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]
private def rect (a b : ℤ) := xb a ++ yb b ++ xb (-a) ++ yb (-b)
private theorem fr (a b : ℤ) (p : H) : (rect a b).foldr step p = ⟨p.a,p.b,p.c+a*b⟩ := by
  simp [rect,List.foldr_append,fx,fy] <;> ring
private theorem lr (a b : ℤ) : (rect a b).length = 2*(a.natAbs+b.natAbs) := by simp [rect,xb,yb]; omega
private theorem lb (w : List Letter) : |(eval w).a| + |(eval w).b| ≤ (w.length : ℤ) ∧ 2*|(eval w).c| ≤ (w.length : ℤ)*((w.length : ℤ)-1) := by
  induction w with
  | nil => norm_num [eval]
  | cons l w ih =>
    rcases ih with ⟨hab,hc⟩
    change |(step l (eval w)).a| + |(step l (eval w)).b| ≤ _ ∧ 2*|(step l (eval w)).c| ≤ _
    have hb : |(eval w).b| ≤ (w.length : ℤ) := by linarith [abs_nonneg (eval w).a]
    cases l <;> simp only [step,List.length_cons,Nat.cast_add,Nat.cast_one] <;> constructor <;> first | linarith [abs_add_le (eval w).a 1, abs_sub (eval w).a 1, abs_add_le (eval w).b 1, abs_sub (eval w).b 1, abs_one (α := ℤ)] | nlinarith [abs_add_le (eval w).c (eval w).b, abs_sub (eval w).c (eval w).b, Nat.cast_nonneg (α := ℤ) w.length]
end HeisEstimate

open HeisEstimate in
theorem OMA.solution : type_of% @OMA.S_mo_404051.main := by
  intro p
  constructor
  · let n := p.c.natAbs
    let k := n.sqrt
    let r := n-k*k
    let s := p.c.sign
    have hk : k*k ≤ n := Nat.sqrt_le n
    have hr : r + k*k = n := Nat.sub_add_cancel hk
    have hr' : r ≤ 2*k := by have := Nat.lt_succ_sqrt n; change n < (k+1)*(k+1) at this; nlinarith
    have he : (r : ℤ)+(k : ℤ)*k = (n : ℤ) := by exact_mod_cast hr
    have hs : s*(n : ℤ) = p.c := Int.sign_mul_natAbs _
    have hsa : s.natAbs ≤ 1 := by simp [s,Int.natAbs_sign]; split <;> omega
    refine ⟨yb p.b ++ xb p.a ++ rect (s*k) k ++ rect s r, ?_, ?_⟩
    · have e : s*(r : ℤ) + s*(k : ℤ)*k = p.c := by rw [← hs, ← he]; ring
      simp [eval,List.foldr_append,fr,fx,fy,e]
    · simp only [List.length_append,lr,xb,yb,List.length_replicate,Int.natAbs_mul,Int.natAbs_natCast]
      change _ ≤ _ + 8*k + 2
      nlinarith [Nat.mul_le_mul_right k hsa]
  · intro w hw
    obtain ⟨ha,hc⟩ := lb w
    rw [hw] at ha hc
    refine ⟨?_,hc⟩
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at ha
    exact_mod_cast ha
