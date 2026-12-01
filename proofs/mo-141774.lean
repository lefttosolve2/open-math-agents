import OMAStatements.S_mo_141774
import Mathlib

open OMA.S_mo_141774

/- TRUE (Putnam 2009 A5). If the product of the orders is 2^2009, every order is 2^(v x) and the
v x add up to 2009. Let H be the subgroup of x with x^2 = 1. Right multiplication by H keeps the
order of every x outside H, so card H divides the sum of v over the complement of H, while the sum
over H is card H - 1. Hence card H divides 2010; it is a power of 2, so card H is 1 or 2. If it is 1
the group is trivial. If it is 2, the squaring map has fibres of size at most 2, so the 2^j-torsion
has at most 2^j elements, the group is cyclic of order 2^e (e = the largest v), and the sum is
the sum of i * phi(2^i) for i at most e, which is 1793 for e = 8 and at least 2304 for e at least 9. -/

lemma hv_ord_mul {G : Type*} [CommGroup G] (hpow : ∀ y : G, ∃ v, orderOf y = 2 ^ v)
    (x k : G) (hx : x ^ 2 ≠ 1) (hk : k ^ 2 = 1) : orderOf (x * k) ∣ orderOf x := by
  obtain ⟨v, hv⟩ := hpow x
  have hv2 : 2 ≤ v := by
    by_contra hc
    apply hx
    have : orderOf x ∣ 2 := by
      rw [hv]
      have : 2 ^ v ∣ 2 ^ 1 := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    exact orderOf_dvd_iff_pow_eq_one.1 this
  apply orderOf_dvd_of_pow_eq_one
  rw [mul_pow, pow_orderOf_eq_one, one_mul]
  have e : orderOf x = 2 * 2 ^ (v - 1) := by
    rw [hv, ← pow_succ']; congr 1; omega
  rw [e, pow_mul, hk, one_pow]

lemma hv_ord_eq {G : Type*} [CommGroup G] (hpow : ∀ y : G, ∃ v, orderOf y = 2 ^ v)
    (x k : G) (hx : x ^ 2 ≠ 1) (hk : k ^ 2 = 1) : orderOf (x * k) = orderOf x := by
  apply Nat.dvd_antisymm (hv_ord_mul hpow x k hx hk)
  have h1 : (x * k) ^ 2 ≠ 1 := by rwa [mul_pow, hk, mul_one]
  have h2 : k⁻¹ ^ 2 = 1 := by rw [inv_pow, hk, inv_one]
  have := hv_ord_mul hpow (x * k) k⁻¹ h1 h2
  rwa [mul_inv_cancel_right] at this

lemma hv_coset_dvd {G : Type*} [CommGroup G] [Fintype G] (K : Subgroup G) (F : G → ℕ)
    (hF : ∀ x, ∀ k ∈ K, F (x * k) = F x) : Nat.card K ∣ ∑ x, F x := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset G) (fun x : G => (QuotientGroup.mk x : G ⧸ K)) F]
  apply Finset.dvd_sum
  intro q _
  have hc : ∀ x ∈ Finset.univ.filter (fun x : G => (x : G ⧸ K) = q), F x = F q.out := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have h1 : (x : G ⧸ K) = (q.out : G ⧸ K) := by rw [hx.2, QuotientGroup.out_eq']
    rw [QuotientGroup.eq] at h1
    have := hF x _ h1
    rw [mul_inv_cancel_left] at this
    exact this.symm
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  apply Dvd.dvd.mul_right
  have hcard : (Finset.univ : Finset K).card = (Finset.univ.filter (fun x : G => (x : G ⧸ K) = q)).card := by
    apply Finset.card_bij (fun (k : K) _ => q.out * k)
    · intro k _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [QuotientGroup.mk_mul_of_mem q.out k.2, QuotientGroup.out_eq']⟩
    · intro a _ b _ hab
      exact Subtype.ext (mul_left_cancel hab)
    · intro b hb
      rw [Finset.mem_filter] at hb
      have h1 : (q.out : G ⧸ K) = (b : G ⧸ K) := by rw [hb.2, QuotientGroup.out_eq']
      rw [QuotientGroup.eq] at h1
      exact ⟨⟨_, h1⟩, Finset.mem_univ _, by simp⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hcard]

lemma hv_fiber {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hS : (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card ≤ n) (j : ℕ) :
    (Finset.univ.filter (fun x : G => x ^ (2 ^ (j + 1)) = 1)).card ≤
      n * (Finset.univ.filter (fun x : G => x ^ (2 ^ j) = 1)).card := by
  set s := Finset.univ.filter (fun x : G => x ^ (2 ^ (j + 1)) = 1) with hs
  have h1 := Finset.card_le_mul_card_image s n (f := fun x => x ^ 2) ?_
  · refine le_trans h1 (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hs, Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, ← pow_succ']
    exact hx.2
  · intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨x0, _, hx0⟩ := hb
    refine le_trans ?_ hS
    apply Finset.card_le_card_of_injOn (fun x => x * x0⁻¹)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, hx.2, inv_pow, ← hx0, mul_inv_cancel]
    · intro a _ b _ hab
      exact mul_right_cancel hab

lemma hv_torsion {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hS : (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card ≤ 2) (j : ℕ) :
    (Finset.univ.filter (fun x : G => x ^ (2 ^ j) = 1)).card ≤ 2 ^ j := by
  induction j with
  | zero =>
    have : Finset.univ.filter (fun x : G => x ^ (2 ^ 0) = 1) = {1} := by
      ext x; simp
    rw [this]; simp
  | succ j ih =>
    refine le_trans (hv_fiber 2 hS j) ?_
    rw [pow_succ]; omega

lemma hv_numeric (e : ℕ) : ∑ i ∈ Finset.range (e + 1), i * Nat.totient (2 ^ i) ≠ 2009 := by
  have hi : ∀ i, i * Nat.totient (2 ^ i) = i * 2 ^ (i - 1) := by
    intro i
    cases i with
    | zero => simp
    | succ i => rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp
  by_cases he : e ≤ 8
  · rw [Finset.sum_congr rfl (fun i _ => hi i)]
    interval_cases e <;> simp [Finset.sum_range_succ]
  · have h9 : 9 ∈ Finset.range (e + 1) := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun i => i * Nat.totient (2 ^ i)) (fun i _ => Nat.zero_le _) h9
    have ht : Nat.totient (2 ^ 9) = 256 := by
      rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)]; norm_num
    simp only [ht] at this
    omega

theorem OMA.solution : type_of% @OMA.S_mo_141774.main := by
  intro G _ _ hP
  classical
  have hpow : ∀ x : G, ∃ v, orderOf x = 2 ^ v := by
    intro x
    have h := Finset.dvd_prod_of_mem (fun x : G => orderOf x) (Finset.mem_univ x)
    rw [hP] at h
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
    exact ⟨i, hi⟩
  choose v hv using hpow
  have hpow : ∀ x : G, ∃ w, orderOf x = 2 ^ w := fun x => ⟨v x, hv x⟩
  have hinj : ∀ a b : ℕ, 2 ^ a = 2 ^ b → a = b := fun a b h => Nat.pow_right_injective le_rfl h
  have hsum : ∑ x, v x = 2009 := by
    apply hinj
    rw [← Finset.prod_pow_eq_pow_sum, ← hP]
    exact Finset.prod_congr rfl (fun x _ => (hv x).symm)
  set S := Finset.univ.filter (fun x : G => x ^ 2 = 1) with hSdef
  have h1S : (1 : G) ∈ S := by rw [hSdef, Finset.mem_filter]; simp
  have hv1 : v 1 = 0 := by
    apply hinj; rw [← hv, orderOf_one]; rfl
  have hvS : ∀ x ∈ S, x ≠ 1 → v x = 1 := by
    intro x hx hx1
    rw [hSdef, Finset.mem_filter] at hx
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply hinj; rw [← hv, orderOf_eq_prime hx.2 hx1]; rfl
  -- the sum over S
  have hsumS : ∑ x ∈ S, v x = S.card - 1 := by
    rw [← Finset.add_sum_erase S v h1S, hv1, zero_add]
    rw [Finset.sum_congr rfl (fun x hx => hvS x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem h1S]
  -- the subgroup H
  set H := (powMonoidHom 2 : G →* G).ker with hH
  have memH : ∀ x, x ∈ H ↔ x ^ 2 = 1 := by
    intro x; rw [hH, MonoidHom.mem_ker, powMonoidHom_apply]
  have hcardH : Nat.card H = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hSdef]
    congr 1; ext x; simp [memH]
  -- divisibility
  set F : G → ℕ := fun x => if x ^ 2 = 1 then 0 else v x with hF
  have hFinv : ∀ x, ∀ k ∈ H, F (x * k) = F x := by
    intro x k hk
    rw [memH] at hk
    by_cases hx : x ^ 2 = 1
    · have : (x * k) ^ 2 = 1 := by rw [mul_pow, hx, hk, one_mul]
      simp [hF, hx, this]
    · have : (x * k) ^ 2 ≠ 1 := by rwa [mul_pow, hk, mul_one]
      simp only [hF, hx, this, if_false]
      apply hinj; rw [← hv, ← hv]; exact hv_ord_eq hpow x k hx hk
  have hdvd := hv_coset_dvd H F hFinv
  have hsplit : ∑ x, v x = ∑ x, F x + ∑ x ∈ S, v x := by
    rw [hSdef, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ^ 2 = 1 <;> simp [hF, hx]
  have hSpos : 1 ≤ S.card := Finset.card_pos.2 ⟨1, h1S⟩
  have h2010 : S.card ∣ 2010 := by
    rw [hcardH] at hdvd
    have e : 2010 = ∑ x, F x + S.card := by omega
    rw [e]; exact Nat.dvd_add hdvd dvd_rfl
  -- card H is a power of 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpg : IsPGroup 2 H := by
    intro g
    refine ⟨1, ?_⟩
    apply Subtype.ext
    simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
    exact (memH g).1 g.2
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 hpg
  rw [hcardH] at hr
  have hr1 : r ≤ 1 := by
    by_contra hc
    have : 2 ^ 2 ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
    rw [← hr] at this
    have := Nat.dvd_trans this h2010
    omega
  interval_cases r
  · -- S = {1}: the group is trivial
    have hS1 : ∀ y : G, y ^ 2 = 1 → y = 1 := by
      intro y hy
      have hyS : y ∈ S := by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hy⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by simpa using hr)
      rw [ha, Finset.mem_singleton] at hyS h1S
      rw [hyS, h1S]
    have hv0 : ∀ x, v x = 0 := by
      intro x
      by_contra hc
      have hy : (x ^ (2 ^ (v x - 1))) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), ← hv, pow_orderOf_eq_one]
      have h3 := orderOf_dvd_of_pow_eq_one (hS1 _ hy)
      rw [hv] at h3
      have := Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2) |>.1 h3
      omega
    simp [hv0] at hsum
  · -- card S = 2: the group is cyclic
    have hS2 : S.card ≤ 2 := by simp at hr; omega
    obtain ⟨g, -, hg⟩ := Finset.exists_max_image Finset.univ v ⟨1, Finset.mem_univ _⟩
    have hall : ∀ x : G, x ^ (2 ^ v g) = 1 := by
      intro x
      have : orderOf x ∣ 2 ^ v g := by rw [hv]; exact Nat.pow_dvd_pow 2 (hg x (Finset.mem_univ _))
      exact orderOf_dvd_iff_pow_eq_one.1 this
    have hT := hv_torsion hS2 (v g)
    have hfull : Finset.univ.filter (fun x : G => x ^ (2 ^ v g) = 1) = Finset.univ := by
      ext x; simp [hall x]
    rw [hfull, Finset.card_univ] at hT
    have hle : Fintype.card G ≤ orderOf g := by rw [hv]; exact hT
    have hge : orderOf g ≤ Fintype.card G := orderOf_le_card_univ
    have : IsCyclic G := isCyclic_of_card_le_orderOf g (by rw [Nat.card_eq_fintype_card]; exact hle)
    have hcard : Fintype.card G = 2 ^ v g := by rw [← hv]; omega
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (v g + 1))
      (g := v) (fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hg x (Finset.mem_univ _)))) v
    rw [← hfib] at hsum
    apply hv_numeric (v g)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i hi
    have hcongr : ∀ x ∈ Finset.univ.filter (fun x => v x = i), v x = i := by
      intro x hx; exact (Finset.mem_filter.1 hx).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hd : 2 ^ i ∣ Fintype.card G := by
      rw [hcard]; exact Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [← IsCyclic.card_orderOf_eq_totient hd]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hv]
    exact ⟨fun h => hinj _ _ h, fun h => by rw [h]⟩
