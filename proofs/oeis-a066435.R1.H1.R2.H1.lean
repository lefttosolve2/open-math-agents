import OMAReductions.R_oeis_a066435_R1_H1_R2

-- Credit: @para1lel
namespace SigmaDensity
open ArithmeticFunction Finset

theorem exact_once {m p x : ℕ} (hp : p.Prime) (hm : m∣p+1) (hx : p∣x) (hx2 : ¬p^2∣x) :
    m ∣ sigma 1 x := by
  obtain ⟨t,rfl⟩ := hx
  have hc : p.Coprime t := hp.coprime_iff_not_dvd.mpr fun hd => hx2 (by simpa [pow_two] using Nat.mul_dvd_mul_left p hd)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  have hf : sigma 1 p=p+1 := by simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp
  rw [hf]; exact hm.trans (dvd_mul_right ..)


end SigmaDensity
namespace SigmaDensity
open Finset ArithmeticFunction

def blocked (b : ℕ) : Prop :=
  (b%2=0 ∧ b%10≠2) ∨ (b%6=1 ∧ b%78≠7)
instance (b : ℕ) : Decidable (blocked b) := by unfold blocked; infer_instance

theorem blocked_card : ((range 390).filter blocked).card=216 := by decide +kernel

private theorem pow_four (b : ℕ) : 4^b ≡ 4^(b%390) [MOD 88725] := by
  have hp : 4^390 ≡ 1 [MOD 88725] := by decide +kernel
  calc 4^b = 4^(b%390) * (4^390)^(b/390) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
       _ ≡ 4^(b%390) * 1^(b/390) [MOD 88725] := (hp.pow _).mul_left _
       _ = _ := by simp

private theorem check (r : Fin 390) : blocked r →
    ((5 ∣ 4^(r:ℕ)+9 ∧ ¬25 ∣ 4^(r:ℕ)+9 ∧ ¬3 ∣ 2*4^(r:ℕ)+12) ∨
    (13 ∣ 4^(r:ℕ)+9 ∧ ¬169 ∣ 4^(r:ℕ)+9 ∧ ¬7 ∣ 2*4^(r:ℕ)+12)) := by
  revert r; decide +kernel

theorem excluded (b : ℕ) (hb : blocked b) : sigma 1 (4^b+9) ≠ sigma 1 (4^b)+sigma 1 9 := by
  have hx := pow_four b
  have h1 := hx.add_right 9
  have h2 := (hx.mul_left 2).add_right 12
  let r : Fin 390 := ⟨b%390,Nat.mod_lt _ (by decide)⟩
  have hr : blocked r := by
    simpa [r,blocked,Nat.mod_mod_of_dvd _ (by decide : 2∣390),Nat.mod_mod_of_dvd _ (by decide : 10∣390),
      Nat.mod_mod_of_dvd _ (by decide : 6∣390),Nat.mod_mod_of_dvd _ (by decide : 78∣390)] using hb
  have hpow (k : ℕ) : sigma 1 (2^k)+1=2^(k+1) := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 2)]
    induction k with
    | zero => decide
    | succ k ih => rw [sum_range_succ,pow_succ (n:=k+1)]; omega
  have h4 : sigma 1 (4^b)+1=2*4^b := by
    have h := hpow (2*b)
    rw [pow_succ, pow_mul,show (2:ℕ)^2=4 by decide] at h; omega
  intro he
  have he' : sigma 1 (4^b+9)=2*4^b+12 := by rw [he,show sigma 1 9=13 by decide]; omega
  rcases check r hr with ⟨h5,h25,h3⟩|⟨h13,h169,h7⟩
  · have h := exact_once (m:=3) (by decide : Nat.Prime 5) (by decide) ((h1.dvd_iff (by decide : 5∣88725)).mpr h5)
      (fun hh => h25 ((h1.dvd_iff (by decide : 25∣88725)).mp hh))
    exact h3 ((h2.dvd_iff (by decide : 3∣88725)).mp (he' ▸ h))
  · have h := exact_once (m:=7) (by decide : Nat.Prime 13) (by decide) ((h1.dvd_iff (by decide : 13∣88725)).mpr h13)
      (fun hh => h169 ((h1.dvd_iff (by decide : 169∣88725)).mp hh))
    exact h7 ((h2.dvd_iff (by decide : 7∣88725)).mp (he' ▸ h))
end SigmaDensity

theorem OMA.solution : OMA.R_oeis_a066435_R1_H1_R2.H1 := SigmaDensity.excluded
