import OMAStatements.S_mo_177482
import Mathlib

def OMA.pruefer2 : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ (2 ^ k) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨k1, h1⟩ ⟨k2, h2⟩
    refine ⟨k1 + k2, ?_⟩
    rw [mul_pow, pow_add, pow_mul, h1, one_pow, mul_comm (2 ^ k1) (2 ^ k2), pow_mul, h2, one_pow,
      mul_one]
  inv_mem' := by
    rintro a ⟨k, h⟩
    exact ⟨k, by rw [inv_pow, h, inv_one]⟩

lemma OMA.key (x y : ℂˣ) (a b : ℕ) (hx : orderOf x = 2 ^ a) (hy : y ^ (2 ^ b) = 1)
    (hba : b ≤ a) : y ∈ Subgroup.zpowers x := by
  have hp : IsPrimitiveRoot x (2 ^ a) := hx ▸ IsPrimitiveRoot.orderOf x
  haveI : NeZero (2 ^ a) := ⟨by positivity⟩
  rw [hp.zpowers_eq, mem_rootsOfUnity]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hba
  rw [pow_add, pow_mul, hy, one_pow]

lemma OMA.exists_order (z : ℂˣ) (hz : z ∈ OMA.pruefer2) : ∃ a : ℕ, orderOf z = 2 ^ a := by
  obtain ⟨k, hk⟩ := hz
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨a, ha⟩

lemma OMA.chain_aux (H K : Subgroup OMA.pruefer2) (h k : OMA.pruefer2) (hH : h ∈ H)
    (a b : ℕ) (ha : orderOf (h : ℂˣ) = 2 ^ a) (hb : orderOf (k : ℂˣ) = 2 ^ b) (hba : b ≤ a) :
    k ∈ H := by
  have hmem := OMA.key (h : ℂˣ) (k : ℂˣ) a b ha (by rw [← hb]; exact pow_orderOf_eq_one _) hba
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hk : k = h ^ n := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hn.symm)
  rw [hk]
  exact Subgroup.zpow_mem _ hH n

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  refine ⟨OMA.pruefer2, ?_, ?_⟩
  · have hmem : ∀ n : ℕ, ∃ z : ℂˣ, z ∈ OMA.pruefer2 ∧ orderOf z = 2 ^ n := by
      intro n
      have h0 : (2 ^ n : ℕ) ≠ 0 := by positivity
      have hp := Complex.isPrimitiveRoot_exp (2 ^ n) h0
      obtain ⟨u, hu⟩ := hp.isUnit h0
      rw [← hu, IsPrimitiveRoot.coe_units_iff] at hp
      exact ⟨u, ⟨n, hp.pow_eq_one⟩, hp.eq_orderOf.symm⟩
    choose f hf1 hf2 using hmem
    refine Infinite.of_injective (fun n => (⟨f n, hf1 n⟩ : OMA.pruefer2)) ?_
    intro m n hmn
    have hfe : f m = f n := congrArg Subtype.val hmn
    have h2 : 2 ^ m = 2 ^ n := by rw [← hf2 m, ← hf2 n, hfe]
    exact Nat.pow_right_injective (le_refl 2) h2
  · intro H K
    by_contra hcon
    push_neg at hcon
    obtain ⟨hHK, hKH⟩ := hcon
    obtain ⟨h, hH, hK⟩ := SetLike.not_le_iff_exists.mp hHK
    obtain ⟨k, kK, kH⟩ := SetLike.not_le_iff_exists.mp hKH
    obtain ⟨a, ha⟩ := OMA.exists_order (h : ℂˣ) h.2
    obtain ⟨b, hb⟩ := OMA.exists_order (k : ℂˣ) k.2
    rcases le_total b a with hba | hab
    · exact kH (OMA.chain_aux H K h k hH a b ha hb hba)
    · exact hK (OMA.chain_aux K H k h kK b a hb ha hab)
