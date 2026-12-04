import OMAStatements.S_mo_177482

namespace OMA.P_mo_177482

open OMA.S_mo_177482

theorem solution : type_of% @OMA.S_mo_177482.main := by
  let G : Subgroup ℂˣ :=
    { carrier := {z : ℂˣ | ∃ n : ℕ, z ^ (2 ^ n) = 1}
      mul_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨max m n, ?_⟩
        rw [mul_pow]
        have hm' : x ^ (2 ^ max m n) = 1 := by
          have hd : 2 ^ m ∣ 2 ^ max m n := pow_dvd_pow 2 (le_max_left m n)
          rcases hd with ⟨k, hk⟩
          rw [hk, pow_mul, hm, one_pow]
        have hn' : y ^ (2 ^ max m n) = 1 := by
          have hd : 2 ^ n ∣ 2 ^ max m n := pow_dvd_pow 2 (le_max_right m n)
          rcases hd with ⟨k, hk⟩
          rw [hk, pow_mul, hn, one_pow]
        rw [hm', hn', one_mul]
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by
        rintro x ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [inv_pow, hn, inv_one] }
  refine ⟨G, ?_, ?_⟩
  · -- Infinite G: n ↦ exp(2πi / 2^n) has exact order 2^n
    let f : ℕ → G := fun n =>
      ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℕ))) (Complex.exp_ne_zero _),
        ⟨n, by
          ext
          simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
          rw [← Complex.exp_nat_mul]
          have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))
          rw [mul_div_cancel₀ _ hne]
          exact Complex.exp_two_pi_mul_I⟩⟩
    have hord : ∀ n : ℕ, orderOf (f n) = 2 ^ n := by
      intro n
      apply orderOf_eq_of_pow_and_pow_div_prime (pow_pos (by norm_num) n)
      · ext
        simp only [Subgroup.coe_pow, OneMemClass.coe_one, Units.val_pow_eq_pow_val,
          Units.val_mk0, Units.val_one, f]
        rw [← Complex.exp_nat_mul]
        have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))
        rw [mul_div_cancel₀ _ hne]
        exact Complex.exp_two_pi_mul_I
      · intro p hp hdvd
        have hp2 : p = 2 := by
          have := hp.dvd_of_dvd_pow hdvd
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
        subst hp2
        intro h1
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          simp at hdvd
        have hval := congrArg (fun x : G => ((x : ℂˣ) : ℂ)) h1
        simp only [Subgroup.coe_pow, OneMemClass.coe_one, Units.val_pow_eq_pow_val,
          Units.val_mk0, Units.val_one, f] at hval
        rw [← Complex.exp_nat_mul] at hval
        have hdiv : 2 ^ n / 2 = 2 ^ (n - 1) := by
          have : 2 ^ n = 2 ^ (n - 1) * 2 := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          rw [this, Nat.mul_div_cancel _ (by norm_num)]
        rw [hdiv] at hval
        have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))
        have harg : ((2 ^ (n - 1) : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ)) =
            ↑Real.pi * Complex.I := by
          have h2 : ((2 ^ n : ℕ) : ℂ) = 2 * ((2 ^ (n - 1) : ℕ) : ℂ) := by
            have : 2 ^ n = 2 * 2 ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
            exact_mod_cast this
          have hne' : ((2 ^ (n - 1) : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
          rw [h2]
          field_simp [hne']
        rw [harg, Complex.exp_pi_mul_I] at hval
        norm_num at hval
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have heq : 2 ^ m = 2 ^ n := by rw [← hord m, ← hord n, hmn]
      exact Nat.pow_right_injective (by norm_num) heq
    exact Infinite.of_injective f hf_inj
  · -- Linearly ordered subgroup lattice: if ¬ H ≤ K, then K ≤ H
    intro H K
    by_cases hHK : H ≤ K
    · exact Or.inl hHK
    · right
      rw [SetLike.not_le_iff_exists] at hHK
      obtain ⟨h, hhH, hhK⟩ := hHK
      -- Show any k ∈ K lies in H by comparing orders!
      have hcyclic_pow : ∀ (x y : G), orderOf y ∣ orderOf x → y ∈ Subgroup.zpowers x := by
        intro x y hdvd
        obtain ⟨nx, hnx⟩ := x.2
        obtain ⟨ny, hny⟩ := y.2
        have hox_pos : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨2 ^ nx, pow_pos (by norm_num) nx, Subtype.ext hnx⟩)
        have hoy_pos : 0 < orderOf y := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨2 ^ ny, pow_pos (by norm_num) ny, Subtype.ext hny⟩)
        have hpow_y : (y : ℂˣ) ^ orderOf x = 1 := by
          rcases hdvd with ⟨q, hq⟩
          have hy1 : y ^ orderOf y = 1 := pow_orderOf_eq_one y
          have hy2 : y ^ orderOf x = 1 := by rw [hq, pow_mul, hy1, one_pow]
          exact congrArg Subtype.val hy2
        -- In ℂˣ, roots of X^m - 1 have cardinality ≤ m, and zpowers x already has m distinct elements
        let m := orderOf x
        have hm_pos : 0 < m := hox_pos
        let S : Finset ℂ := (Finset.range m).image (fun k => ((x : ℂˣ) : ℂ) ^ k)
        have hS_card : S.card = m := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_range] at ha hb
          have hpow : x ^ a = x ^ b := by
            ext; exact hab
          exact Nat.mod_eq_of_lt ha ▸ Nat.mod_eq_of_lt hb ▸
            (pow_eq_pow_iff_modEq.mp hpow)
        have hpoly_ne : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)) ≠ 0 :=
          Polynomial.X_pow_sub_C_ne_zero hm_pos 1
        have hS_sub : S ⊆ (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.toFinset := by
          intro z hz
          rw [Finset.mem_image] at hz
          rcases hz with ⟨k, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C]
          rw [← pow_mul, mul_comm k m, pow_mul]
          have hx1 : ((x : ℂˣ) : ℂ) ^ m = 1 := by
            rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, pow_orderOf_eq_one]
            rfl
          rw [hx1, one_pow, sub_self]
        have hroots_le : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.toFinset.card ≤ m :=
          le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _)
            (by rw [Polynomial.natDegree_X_pow_sub_C]))
        have hS_eq : S = (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.toFinset :=
          Finset.eq_of_subset_of_card_le hS_sub (by omega)
        have hy_mem : ((y : ℂˣ) : ℂ) ∈ S := by
          rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C]
          have : ((y : ℂˣ) : ℂ) ^ m = 1 := by
            rw [← Units.val_pow_eq_pow_val]
            exact congrArg Units.val hpow_y
          rw [this, sub_self]
        rw [Finset.mem_image] at hy_mem
        rcases hy_mem with ⟨k, _, hk⟩
        refine ⟨(k : ℤ), ?_⟩
        dsimp only
        rw [zpow_natCast]
        ext
        exact hk
      have hord_pow2 : ∀ g : G, ∃ e : ℕ, orderOf g = 2 ^ e := by
        intro g
        obtain ⟨n, hn⟩ := g.2
        have hdvd : orderOf g ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hn))
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        exact ⟨k, hk⟩
      intro k hkK
      obtain ⟨eh, heh⟩ := hord_pow2 h
      obtain ⟨ek, hek⟩ := hord_pow2 k
      by_cases hle : ek ≤ eh
      · have hdvd : orderOf k ∣ orderOf h := by
          rw [hek, heh]; exact pow_dvd_pow 2 hle
        have hmem := hcyclic_pow h k hdvd
        rcases hmem with ⟨m, rfl⟩
        exact H.zpow_mem hhH m
      · exfalso
        have hdvd : orderOf h ∣ orderOf k := by
          rw [heh, hek]; exact pow_dvd_pow 2 (by omega)
        have hmem := hcyclic_pow k h hdvd
        rcases hmem with ⟨m, rfl⟩
        exact hhK (K.zpow_mem hkK m)

end OMA.P_mo_177482

theorem OMA.solution : type_of% @OMA.S_mo_177482.main :=
  OMA.P_mo_177482.solution
