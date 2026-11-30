import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign

/-!
Credit: @zuzztrugga

Every even-order finite nonabelian simple group has order divisible by `4`.
The proof uses the sign of the left regular representation of an involution.
-/

namespace OMA.SimpleOrderDivFour

private lemma cycle_card_eq_two_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {σ c : Equiv.Perm α} (hσ2 : σ ^ 2 = 1) (hc : c ∈ σ.cycleFactorsFinset) :
    c.support.card = 2 := by
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc
  rcases hc with ⟨hcyc, hagree⟩
  obtain ⟨a, ha⟩ := hcyc.nonempty_support
  have hca_mem : c a ∈ c.support := Equiv.Perm.apply_mem_support.mpr ha
  have hca_ne : c a ≠ a := Equiv.Perm.mem_support.mp ha
  have hcc : c (c a) = a := by
    rw [hagree _ hca_mem, hagree _ ha]
    have h2 : (σ ^ 2) a = a := by rw [hσ2]; rfl
    simpa [pow_two] using h2
  have hpow : ∀ n : ℕ, (c ^ n) a = a ∨ (c ^ n) a = c a := by
    intro n
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · right; rw [h]
      · left; rw [h, hcc]
  have hsupp : c.support = {a, c a} := by
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hb
      obtain ⟨n, hn⟩ := (hcyc.sameCycle (Equiv.Perm.mem_support.mp ha)
        (Equiv.Perm.mem_support.mp hb)).exists_nat_pow_eq
      rcases hpow n with h | h
      · left; exact hn.symm.trans h
      · right; exact hn.symm.trans h
    · rintro (rfl | rfl)
      · exact ha
      · exact hca_mem
  rw [hsupp, Finset.card_pair hca_ne.symm]

end OMA.SimpleOrderDivFour

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1.H1 := by
  classical
  intro S _ _ _ hnc hev
  by_contra hndvd4
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨k, hk⟩ := hev
  have hcard : Fintype.card S = 2 * k := by
    rw [← Nat.card_eq_fintype_card, hk, two_mul]
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    omega
  have h2dvd : 2 ∣ Fintype.card S := by rw [hcard]; exact dvd_mul_right 2 k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  have ht_ne : t ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at ht
    omega
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  let φ : S →* Equiv.Perm S := MulAction.toPermHom S S
  let σ : Equiv.Perm S := φ t
  have hσ2 : σ ^ 2 = 1 := by
    dsimp only [σ]
    rw [← map_pow, ht2, map_one]
  have hnofix : ∀ x : S, σ x ≠ x := by
    intro x hx
    have hmul : t * x = x := hx
    exact ht_ne (mul_right_cancel (b := x) (by simpa using hmul))
  have hfix_empty : IsEmpty (Function.fixedPoints σ) := ⟨fun x => hnofix x.1 x.2⟩
  have hct_eq : ∀ n ∈ σ.cycleType, n = 2 := by
    intro n hn
    rw [Equiv.Perm.cycleType_def] at hn
    simp only [Multiset.mem_map, Finset.mem_val] at hn
    obtain ⟨c, hc, rfl⟩ := hn
    exact OMA.SimpleOrderDivFour.cycle_card_eq_two_of_sq_eq_one hσ2 hc
  have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hct_eq⟩
  have hfix0 : Fintype.card (Function.fixedPoints σ) = 0 := @Fintype.card_eq_zero _ _ hfix_empty
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [Equiv.Perm.sign_of_cycleType_eq_replicate (by omega : 0 < 2) hrep]
    have hnot_odd : ¬ Odd (2 : ℕ) := by decide
    rw [if_neg hnot_odd, hfix0, Nat.sub_zero, hcard, Nat.mul_div_cancel_left _ (by omega)]
    exact hk_odd.neg_one_pow
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψt : ψ t ≠ 1 := by
    change Equiv.Perm.sign σ ≠ 1
    rw [hsign]
    decide
  have hker_ne : ψ.ker ≠ ⊤ := by
    intro htop
    have : t ∈ ψ.ker := htop ▸ Subgroup.mem_top t
    exact hψt this
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance).resolve_right hker_ne
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  exact hnc ⟨⟨fun a b => hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
