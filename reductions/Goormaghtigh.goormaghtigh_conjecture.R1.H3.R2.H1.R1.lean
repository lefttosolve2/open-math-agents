import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2

-- Credit: @ledester
/- Cross-divisibility of the two tails, followed by reduction of each
base modulo the other. Consecutive bases force an odd longer length. -/
namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2_H1_R1
open Goormaghtigh
open OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2

def H1 : Prop := ∀ x n t : ℕ, 2 ≤ x → 4 ≤ n → 2 ≤ t →
    x ∣ n-1 → Odd (n+t) → repunit x (n+t) = repunit (x+1) n →
    repunit x (n+t) = 31 ∨ repunit x (n+t) = 8191

def H2 : Prop := ∀ x d n t : ℕ, 2 ≤ x → 4 ≤ n → 2 ≤ t → 2 ≤ d →
    x.Coprime d → d ∣ repunit x t → x ∣ repunit d (n-1) →
    x+d ∣ repunit x (n+t-1) → (d^2)^(n+t-1) ≡ 1 [MOD x+d] →
    repunit x (n+t) = repunit (x+d) n →
    repunit x (n+t) = 31 ∨ repunit x (n+t) = 8191

section Proof

private theorem reduce_base (x d k : ℕ) :
    repunit (x+d) k ≡ repunit d k [MOD x] := by
  have e : x+d ≡ d [MOD x] := by simp [Nat.ModEq]
  induction k with
  | zero => simp [repunit, Nat.ModEq]
  | succ k ih =>
    rw [repunit_shift,repunit_shift]
    exact (Nat.ModEq.refl 1).add (e.mul ih)

private theorem tail_power {x y k : ℕ} (h : y ∣ repunit x k) :
    x^k ≡ 1 [MOD y] := by
  have e : repunit x k + x^k = 1 + x * repunit x k := by
    rw [← repunit_shift]
    simp [repunit,Finset.sum_range_succ]
  have a := Nat.modEq_zero_iff_dvd.mpr h
  have b := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h x)
  calc
    _ ≡ repunit x k + x^k [MOD y] := by simpa using a.symm.add (Nat.ModEq.refl (x^k))
    _ = 1 + x * repunit x k := e
    _ ≡ 1 [MOD y] := by simpa using (Nat.ModEq.refl 1).add b

private theorem squares (x d : ℕ) : x^2 ≡ d^2 [MOD x+d] := by
  rw [Nat.modEq_iff_dvd]
  refine ⟨(d:ℤ)-x,?_⟩
  push_cast
  ring

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2.H1 := by
  intro A B x d n t hx hn ht hd co gap eq
  have cross : x * repunit x (n+t-1) = (x+d) * repunit (x+d) (n-1) := by
    apply Nat.add_left_cancel (n := 1)
    rw [← repunit_shift,← repunit_shift, Nat.sub_add_cancel (by omega : 1 ≤ n+t),
      Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact eq
  have c : x.Coprime (x+d) := by simpa using co
  have a : x ∣ repunit (x+d) (n-1) :=
    c.dvd_of_dvd_mul_left (by rw [← cross]; exact dvd_mul_right _ _)
  have b : x+d ∣ repunit x (n+t-1) :=
    c.symm.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_right _ _)
  have u := ((reduce_base x d (n-1)).dvd_iff (dvd_refl x)).mp a
  have v := tail_power b
  by_cases h : d = 1
  · subst d
    have hu : x ∣ n-1 := by simpa [repunit] using u
    have odd : Odd (n+t) := by
      by_contra hno
      have hodd : Odd (n+t-1) := by
        obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hno
        exact ⟨k-1,by omega⟩
      obtain ⟨k,hk⟩ := hodd
      rw [hk,pow_succ,pow_mul] at v
      have he : (x^2)^k * x ≡ x [MOD x+1] := by
        simpa using ((squares x 1).pow k).mul (Nat.ModEq.refl x)
      have hm := he.symm.trans v
      change x%(x+1) = 1%(x+1) at hm
      rw [Nat.mod_eq_of_lt (by omega : x < x+1),Nat.mod_eq_of_lt (by omega : 1 < x+1)] at hm
      omega
    exact A x n t hx hn ht hu odd eq
  · apply B x d n t hx hn ht (by omega) co gap u b _ eq
    have w := ((squares x d).pow (n+t-1)).symm
    apply w.trans
    rw [← pow_mul,Nat.mul_comm, pow_mul]
    simpa using v.pow 2

end Proof
end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2_H1_R1
