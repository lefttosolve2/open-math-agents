import OMAStatements.S_oeis_a295607
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

open OMA.S_oeis_a295607
namespace MissingCover

def witness (r : ℕ) : ℕ := [241, 7, 5, 9, 7, 109, 5, 7, 433, 9, 5, 13, 17, 7, 5, 9, 7, 37, 5, 7, 17, 9, 5, 13, 241, 7, 5, 9, 7, 73, 5, 7, 19, 9, 5, 13, 17, 7, 5, 9, 7, 109, 5, 7, 17, 9, 5, 13, 241, 7, 5, 9, 7, 37, 5, 7, 73, 9, 5, 13, 17, 7, 5, 9, 7, 73, 5, 7, 17, 9, 5, 13].getD r 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma certificate : ∀ r : Fin 72,
    Nat.ModEq (witness r.val) (2^72) 1 ∧ witness r.val ∣ stride ∧
    Nat.ModEq (witness r.val) (2^(r.val+72)+start) 0 ∧
    ¬ Nat.ModEq (witness r.val) (2^((2^(r.val+72)+start-1)%72)) 1 := by
  decide +kernel

lemma pow_remainder {a m L : ℕ} (hc : Nat.ModEq m (a^L) 1) (k : ℕ) :
    Nat.ModEq m (a^k) (a^(k%L)) := by
  have hh := (hc.pow (k/L)).mul_left (a^(k%L))
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using hh

lemma pow_lift {m : ℕ} (hc : Nat.ModEq m (2^72) 1) (k : ℕ) :
    Nat.ModEq m (2^k) (2^(k%72+72)) := by
  apply (pow_remainder hc k).trans
  have hh := hc.mul_left (2^(k%72))
  simpa only [mul_one,←pow_add] using hh.symm

lemma eight_dvd {k : ℕ} (hk : 3 ≤ k) : 8 ∣ 2^k := by
  refine ⟨2^(k-3),?_⟩
  rw [← show (2:ℕ)^3=8 by decide,←pow_add]
  congr 1
  omega

lemma pow_lift72 (k : ℕ) (hk : 3 ≤ k) :
    Nat.ModEq 72 (2^k) (2^(k%72+72)) := by
  have h8 : Nat.ModEq 8 (2^k) (2^(k%72+72)) :=
    (eight_dvd hk).modEq_zero_nat.trans (eight_dvd (show 3 ≤ k%72+72 by omega)).zero_modEq_nat
  have h9 : Nat.ModEq 9 (2^k) (2^(k%72+72)) := pow_lift (by decide) k
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 9)).1 ⟨h8,h9⟩

lemma excluded (k i : ℕ) (hk : 3 ≤ k) :
    ¬ BaseTwoPseudoprime (2^k+start+stride*i) := by
  let r : Fin 72 := ⟨k%72,Nat.mod_lt k (by decide)⟩
  let m := witness r.val
  obtain ⟨hc,hs,hz,hf⟩ := certificate r
  change Nat.ModEq m (2^72) 1 at hc
  change m ∣ stride at hs
  change Nat.ModEq m (2^(r.val+72)+start) 0 at hz
  change ¬ Nat.ModEq m (2^((2^(r.val+72)+start-1)%72)) 1 at hf
  let n := 2^k+start+stride*i
  have hpk : 0 < (2:ℕ)^k := Nat.two_pow_pos k
  have hpr : 0 < (2:ℕ)^(r.val+72) := Nat.two_pow_pos (r.val+72)
  have hstart : 0 < start := by decide
  have hpow : Nat.ModEq m (2^k) (2^(r.val+72)) := pow_lift hc k
  have hdiv : m ∣ n := by
    apply Nat.modEq_zero_iff_dvd.1
    have hh := (hpow.add_right start).add ((dvd_mul_of_dvd_left hs i).modEq_zero_nat)
    exact (by simpa only [add_zero] using hh : Nat.ModEq m n (2^(r.val+72)+start)).trans hz
  have he : Nat.ModEq 72 (n-1) (2^(r.val+72)+start-1) := by
    have hstride : 72 ∣ stride := by decide
    have hh := ((pow_lift72 k hk).add_right (start-1)).add
      ((dvd_mul_of_dvd_left hstride i).modEq_zero_nat)
    have h1 : n-1=2^k+(start-1)+stride*i := by dsimp [n,start];omega
    have h2 : 2^(r.val+72)+start-1=2^(r.val+72)+(start-1) := by unfold start;omega
    rw [h1,h2]
    simpa only [add_zero] using hh
  intro hn
  have hmod : Nat.ModEq m (2^(n-1)) 1 := hn.2.2.of_dvd hdiv
  have hr := pow_remainder hc (n-1)
  have heq : (n-1)%72=(2^(r.val+72)+start-1)%72 := he
  rw [heq] at hr
  exact hf (hr.symm.trans hmod)

lemma odd_and_missing (i : ℕ) : Odd (start+stride*i) ∧
    ∀ n : ℕ, BaseTwoPseudoprime n → offset n ≠ start+stride*i := by
  constructor
  · rw [Nat.odd_iff]
    unfold start stride
    omega
  · intro n hn he
    have hsmall : 8 ≤ n := by
      have ho : offset n ≤ n := Nat.sub_le _ _
      unfold start stride at he
      omega
    have hk : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hsmall
    have hpow := Nat.pow_log_le_self 2 (show n≠0 by omega)
    have hrep : n=2^(Nat.log 2 n)+start+stride*i := by
      unfold offset at he
      omega
    apply excluded (Nat.log 2 n) i hk
    rwa [←hrep]

theorem whole :
    (∀ i : ℕ,Odd (start+stride*i) ∧
      ∀ n : ℕ,BaseTwoPseudoprime n → offset n≠start+stride*i) ∧
    Set.Infinite {d : ℕ | 0 < d ∧ Odd d ∧ ∀ n : ℕ,BaseTwoPseudoprime n → offset n≠d} := by
  refine ⟨odd_and_missing,?_⟩
  have hi : Function.Injective (fun i : ℕ => start+stride*i) := by
    intro a b hab
    change start+stride*a=start+stride*b at hab
    unfold start stride at hab
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro d ⟨i,rfl⟩
  exact ⟨by change 0 < start+stride*i;unfold start stride;omega,odd_and_missing i⟩
end MissingCover

theorem OMA.solution : type_of% @OMA.S_oeis_a295607.main := MissingCover.whole
