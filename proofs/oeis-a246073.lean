import OMAStatements.S_oeis_a246073
-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a246073

open OMA.S_oeis_a246073 Filter Finset

private lemma two_mul_choose_pred (n : ℕ) (hn : 1 ≤ n) :
    2 * Nat.choose (2 * n - 1) (n - 1) = Nat.choose (2 * n) n := by
  cases n with
  | zero => omega
  | succ m =>
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Nat.add_sub_cancel, h2, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
      simpa [show 2 * m + 1 - m = m + 1 by omega] using this
    rw [hsym, two_mul]

/-! ### Cycle helper lemmas -/

private lemma perm_pow_add_apply {α : Type*} (σ : Equiv.Perm α) (a b : ℕ) (x : α) :
    (σ ^ (a + b)) x = (σ ^ a) ((σ ^ b) x) := by
  rw [pow_add, Equiv.Perm.mul_apply]

private lemma perm_pow_mul_fix {α : Type*} (σ : Equiv.Perm α) {d : ℕ} {x : α}
    (h : (σ ^ d) x = x) (k : ℕ) : (σ ^ (k * d)) x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, perm_pow_add_apply, ih, h]

private lemma prime_orbit_inj {α : Type*} {p : ℕ} (hp : p.Prime)
    (σ : Equiv.Perm α) {x : α} (hfix : (σ ^ p) x = x) (hne : σ x ≠ x) :
    ∀ a b : ℕ, a < p → b < p → (σ ^ a) x = (σ ^ b) x → a = b := by
  intro a b ha hb hab
  wlog hle : a ≤ b generalizing a b
  · exact (this b a hb ha hab.symm (by omega)).symm
  by_contra hne_ab
  have hlt : a < b := lt_of_le_of_ne hle hne_ab
  set d := b - a
  have hd0 : 0 < d := by omega
  have hdp : d < p := by omega
  have hfixd : (σ ^ d) x = x := by
    have h1 : (σ ^ a) ((σ ^ d) x) = (σ ^ a) x := by
      rw [← perm_pow_add_apply, show a + d = b by omega, hab.symm]
    exact (σ ^ a).injective h1
  have : Fact p.Prime := ⟨hp⟩
  have hd_ne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd0 hdp
  let u : ℕ := ((d : ZMod p)⁻¹).val
  have hu : (u * d) % p = 1 := by
    have h1 : ((u * d : ℕ) : ZMod p) = (1 : ℕ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hd_ne]
    have h2 : u * d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h2
    exact h2
  have hdiv : u * d = p * (u * d / p) + 1 := by
    have := Nat.div_add_mod (u * d) p
    omega
  have h1 : (σ ^ (u * d)) x = x := perm_pow_mul_fix σ hfixd u
  have h2 : (σ ^ (u * d)) x = σ x := by
    rw [hdiv, add_comm, perm_pow_add_apply, pow_one, mul_comm, perm_pow_mul_fix σ hfix]
  exact hne (h2.symm.trans h1)

private def orbFinset {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (p : ℕ) (x : α) : Finset α :=
  (Finset.range p).image (fun k => (σ ^ k) x)

private lemma mem_orbFinset_self {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    {p : ℕ} (hp : 0 < p) (x : α) : x ∈ orbFinset σ p x := by
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp⟩

private lemma orbFinset_card {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (σ : Equiv.Perm α) {x : α} (hfix : (σ ^ p) x = x) (hne : σ x ≠ x) :
    (orbFinset σ p x).card = p := by
  rw [orbFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact prime_orbit_inj hp σ hfix hne a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab

private lemma orbFinset_mem_apply {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p)
    (σ : Equiv.Perm α) {x : α} (hfix : (σ ^ p) x = x) {y : α} (hy : y ∈ orbFinset σ p x) :
    σ y ∈ orbFinset σ p x := by
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  have h1 : σ ((σ ^ k) x) = (σ ^ (k + 1)) x := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [h1]
  by_cases hkp : k + 1 < p
  · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkp, rfl⟩
  · have : k + 1 = p := by omega
    rw [this, hfix]
    exact mem_orbFinset_self σ hp x

private lemma orbFinset_eq_of_mem {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p)
    (σ : Equiv.Perm α) {x y : α} (hfix : (σ ^ p) x = x) (hy : y ∈ orbFinset σ p x) :
    orbFinset σ p y = orbFinset σ p x := by
  have hpow : ∀ m : ℕ, (σ ^ m) y ∈ orbFinset σ p x := by
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact orbFinset_mem_apply hp σ hfix ih
  have hsub1 : orbFinset σ p y ⊆ orbFinset σ p x := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
    exact hpow m
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  have hfixy : (σ ^ p) ((σ ^ k) x) = (σ ^ k) x := by
    rw [← perm_pow_add_apply, add_comm, perm_pow_add_apply, hfix]
  have hxmem : x ∈ orbFinset σ p ((σ ^ k) x) := by
    by_cases hk0 : k = 0
    · subst hk0; simpa using mem_orbFinset_self σ hp x
    · refine Finset.mem_image.mpr ⟨p - k, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← perm_pow_add_apply, show p - k + k = p by omega, hfix]
  have hpow2 : ∀ m : ℕ, (σ ^ m) x ∈ orbFinset σ p ((σ ^ k) x) := by
    intro m
    induction m with
    | zero => simpa using hxmem
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact orbFinset_mem_apply hp σ hfixy ih
  have hsub2 : orbFinset σ p x ⊆ orbFinset σ p ((σ ^ k) x) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
    exact hpow2 m
  exact Finset.Subset.antisymm hsub1 hsub2

/-! ### Lower bound for all `n ≥ 1` -/

private lemma card_valid_ge (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (2 * n - 1) (n - 1) * (Nat.factorial (n - 1)) ^ 2 ≤ a n := by
  classical
  have h2n : 0 < 2 * n := by omega
  let z0 : Fin (2 * n) := ⟨0, h2n⟩
  let Sset : Finset (Finset (Fin (2 * n))) := (Finset.univ.erase z0).powersetCard (n - 1)
  let dom := (Sset ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (n - 1))))) ×ˢ
    (Finset.univ : Finset (Equiv.Perm (Fin (n - 1))))
  have hdom_card : dom.card = Nat.choose (2 * n - 1) (n - 1) * (Nat.factorial (n - 1)) ^ 2 := by
    simp only [dom, Sset, Finset.card_product, Finset.card_powersetCard, Finset.card_erase_of_mem,
      Finset.mem_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_perm, sq, mul_assoc]
  let cyc : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun ⟨i, hi⟩ => by
        ext; dsimp
        have : (i + 1) % n + (n - 1) ≡ i + 1 + (n - 1) [MOD n] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        rw [Nat.ModEq] at this
        rw [this, show i + 1 + (n - 1) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun ⟨i, hi⟩ => by
        ext; dsimp
        have : (i + (n - 1)) % n + 1 ≡ i + (n - 1) + 1 [MOD n] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        rw [Nat.ModEq] at this
        rw [this, show i + (n - 1) + 1 = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  have hcyc_pow : ∀ (k : ℕ) (i : Fin n), ((cyc ^ k) i).val = (i.val + k) % n := by
    intro k
    induction k with
    | zero => intro ⟨i, hi⟩; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (((cyc ^ k) i).val + 1) % n = (i.val + (k + 1)) % n
      rw [ih i]
      have : (i.val + k) % n + 1 ≡ i.val + k + 1 [MOD n] :=
        Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      rw [Nat.ModEq] at this
      rw [this, add_assoc]
  have hcyc_n : cyc ^ n = 1 := by
    ext i
    rw [Equiv.Perm.one_apply, hcyc_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  -- Construct permutation from ((S, σ₁), σ₂)
  let build : ((Finset (Fin (2 * n)) × Equiv.Perm (Fin (n - 1))) × Equiv.Perm (Fin (n - 1))) →
      Equiv.Perm (Fin (2 * n)) := fun t =>
    if hS : t.1.1 ∈ Sset then
      let S := t.1.1
      let σ₁ := t.1.2
      let σ₂ := t.2
      have hScard : S.card = n - 1 := (Finset.mem_powersetCard.mp hS).2
      have hz0not : z0 ∉ S := fun hz =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hz)).1 rfl
      let S₁ : Finset (Fin (2 * n)) := insert z0 S
      have hS₁card : S₁.card = n := by rw [Finset.card_insert_of_notMem hz0not, hScard]; omega
      let S₂ : Finset (Fin (2 * n)) := S₁ᶜ
      have hS₂card : S₂.card = n := by
        rw [Finset.card_compl, Fintype.card_fin, hS₁card]; omega
      let m₂ : Fin (2 * n) := S₂.min' (Finset.card_pos.mp (by omega))
      let R₂ : Finset (Fin (2 * n)) := S₂.erase m₂
      have hR₂card : R₂.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hS₂card]
      let e₁ : Fin (n - 1) ≃ S := S.orderIsoOfFin hScard |>.toEquiv
      let e₂ : Fin (n - 1) ≃ R₂ := R₂.orderIsoOfFin hR₂card |>.toEquiv
      let f₁ : Fin n → Fin (2 * n) := fun i =>
        if hi : i.val = 0 then z0 else (e₁ (σ₁ ⟨i.val - 1, by omega⟩)).1
      let f₂ : Fin n → Fin (2 * n) := fun i =>
        if hi : i.val = 0 then m₂ else (e₂ (σ₂ ⟨i.val - 1, by omega⟩)).1
      let Bfun : Fin n ⊕ Fin n → Fin (2 * n) := Sum.elim f₁ f₂
      have hf₁_mem : ∀ i : Fin n, f₁ i ∈ S₁ := by
        intro i; dsimp only [f₁]; split_ifs
        · exact Finset.mem_insert_self z0 S
        · exact Finset.mem_insert_of_mem (e₁ _).2
      have hf₂_mem : ∀ i : Fin n, f₂ i ∈ S₂ := by
        intro i; dsimp only [f₂]; split_ifs
        · exact Finset.min'_mem _ _
        · exact Finset.mem_of_mem_erase (e₂ _).2
      have hf₁_inj : Function.Injective f₁ := by
        intro i j hij
        dsimp only [f₁] at hij
        split_ifs at hij with hi hj hj
        · ext; omega
        · exfalso; exact hz0not (hij ▸ (e₁ _).2)
        · exfalso; exact hz0not (hij.symm ▸ (e₁ _).2)
        · have hsub : e₁ (σ₁ ⟨i.val - 1, by omega⟩) = e₁ (σ₁ ⟨j.val - 1, by omega⟩) :=
            Subtype.ext hij
          have hfin : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = ⟨j.val - 1, by omega⟩ :=
            σ₁.injective (e₁.injective hsub)
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          ext; omega
      have hf₂_inj : Function.Injective f₂ := by
        intro i j hij
        dsimp only [f₂] at hij
        split_ifs at hij with hi hj hj
        · ext; omega
        · exfalso; exact (Finset.mem_erase.mp (e₂ _).2).1 hij.symm
        · exfalso; exact (Finset.mem_erase.mp (e₂ _).2).1 hij
        · have hsub : e₂ (σ₂ ⟨i.val - 1, by omega⟩) = e₂ (σ₂ ⟨j.val - 1, by omega⟩) :=
            Subtype.ext hij
          have hfin : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = ⟨j.val - 1, by omega⟩ :=
            σ₂.injective (e₂.injective hsub)
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          ext; omega
      have hB_inj : Function.Injective Bfun := by
        intro x y hxy
        rcases x with i | i <;> rcases y with j | j
        · exact congrArg Sum.inl (hf₁_inj hxy)
        · exfalso
          have h1 := hf₁_mem i
          have h2 := hf₂_mem j
          change f₁ i = f₂ j at hxy
          rw [hxy] at h1
          exact (Finset.mem_compl.mp h2) h1
        · exfalso
          have h1 := hf₂_mem i
          have h2 := hf₁_mem j
          change f₂ i = f₁ j at hxy
          rw [hxy] at h1
          exact (Finset.mem_compl.mp h1) h2
        · exact congrArg Sum.inr (hf₂_inj hxy)
      have hB_bij : Function.Bijective Bfun :=
        (Fintype.bijective_iff_injective_and_card Bfun).mpr
          ⟨hB_inj, by simp [Fintype.card_sum, Fintype.card_fin]; omega⟩
      let B : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective Bfun hB_bij
      B.symm.trans ((Equiv.sumCongr cyc cyc).trans B)
    else 1
  -- Show build maps dom into valid permutations and is injective on dom
  have hbuild_mem : ∀ t ∈ dom,
      build t ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin (2 * n)) =>
        ∀ i : Fin (2 * n), i.val < n → (p ^ n) i = i) := by
    intro t ht
    have hS : t.1.1 ∈ Sset := (Finset.mem_product.mp (Finset.mem_product.mp ht).1).1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i _ => ?_⟩
    dsimp only [build]
    rw [dif_pos hS]
    set B : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective _ _
    have hpow : ∀ k : ℕ,
        (B.symm.trans ((Equiv.sumCongr cyc cyc).trans B)) ^ k =
        B.symm.trans ((Equiv.sumCongr (cyc ^ k) (cyc ^ k)).trans B) := by
      intro k
      induction k with
      | zero => ext x; simp
      | succ k ih =>
        rw [pow_succ, ih]
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
        cases B.symm x <;> simp [pow_succ]
    rw [hpow n, hcyc_n]
    simp
  have hbuild_pow_z0 : ∀ (t : (Finset (Fin (2 * n)) × Equiv.Perm (Fin (n - 1))) ×
      Equiv.Perm (Fin (n - 1))) (hS : t.1.1 ∈ Sset) (k : ℕ) (hk : k < n - 1),
      ((build t) ^ (k + 1)) z0 =
        ((t.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp hS).2).toEquiv
          (t.1.2 ⟨k, hk⟩)).1 := by
    intro t hS k hk
    dsimp only [build]
    rw [dif_pos hS]
    set B : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective _ _
    have hpow : ∀ m : ℕ,
        (B.symm.trans ((Equiv.sumCongr cyc cyc).trans B)) ^ m =
        B.symm.trans ((Equiv.sumCongr (cyc ^ m) (cyc ^ m)).trans B) := by
      intro m
      induction m with
      | zero => ext x; simp
      | succ m ih =>
        rw [pow_succ, ih]
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
        cases B.symm x <;> simp [pow_succ]
    rw [hpow (k + 1)]
    have hB0 : B (Sum.inl ⟨0, by omega⟩) = z0 := by
      simp [B, Equiv.ofBijective_apply]
    have hsym0 : B.symm z0 = Sum.inl ⟨0, by omega⟩ := B.symm_apply_eq.mpr hB0.symm
    simp only [Equiv.trans_apply, hsym0, Equiv.sumCongr_apply, Sum.map_inl]
    have hcyck : (cyc ^ (k + 1)) ⟨0, by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext; rw [hcyc_pow]; simp [Nat.mod_eq_of_lt (by omega : k + 1 < n)]
    rw [hcyck]
    simp [B, Equiv.ofBijective_apply]
  have hbuild_pow_m2 : ∀ (t : (Finset (Fin (2 * n)) × Equiv.Perm (Fin (n - 1))) ×
      Equiv.Perm (Fin (n - 1))) (hS : t.1.1 ∈ Sset) (k : ℕ) (hk : k < n - 1),
      let S₁ := insert z0 t.1.1
      let S₂ := S₁ᶜ
      have hS₂ne : S₂.Nonempty := by
        have hScard : t.1.1.card = n - 1 := (Finset.mem_powersetCard.mp hS).2
        have hz0not : z0 ∉ t.1.1 := fun hz =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hz)).1 rfl
        have hS₁card : S₁.card = n := by rw [Finset.card_insert_of_notMem hz0not, hScard]; omega
        exact Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin, hS₁card]; omega)
      let m₂ := S₂.min' hS₂ne
      let R₂ := S₂.erase m₂
      have hR₂card : R₂.card = n - 1 := by
        have hScard : t.1.1.card = n - 1 := (Finset.mem_powersetCard.mp hS).2
        have hz0not : z0 ∉ t.1.1 := fun hz =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hz)).1 rfl
        have hS₁card : S₁.card = n := by rw [Finset.card_insert_of_notMem hz0not, hScard]; omega
        rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_compl,
          Fintype.card_fin, hS₁card]; omega
      ((build t) ^ (k + 1)) m₂ =
        ((R₂.orderIsoOfFin hR₂card).toEquiv (t.2 ⟨k, hk⟩)).1 := by
    intro t hS k hk S₁ S₂ hS₂ne m₂ R₂ hR₂card
    dsimp only [build]
    rw [dif_pos hS]
    set B : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective _ _
    have hpow : ∀ m : ℕ,
        (B.symm.trans ((Equiv.sumCongr cyc cyc).trans B)) ^ m =
        B.symm.trans ((Equiv.sumCongr (cyc ^ m) (cyc ^ m)).trans B) := by
      intro m
      induction m with
      | zero => ext x; simp
      | succ m ih =>
        rw [pow_succ, ih]
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
        cases B.symm x <;> simp [pow_succ]
    rw [hpow (k + 1)]
    have hBm : B (Sum.inr ⟨0, by omega⟩) = m₂ := by
      simp [B, Equiv.ofBijective_apply, m₂, S₂, S₁]
    have hsymm : B.symm m₂ = Sum.inr ⟨0, by omega⟩ := B.symm_apply_eq.mpr hBm.symm
    simp only [Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inr]
    have hcyck : (cyc ^ (k + 1)) ⟨0, by omega⟩ = ⟨k + 1, by omega⟩ := by
      ext; rw [hcyc_pow]; simp [Nat.mod_eq_of_lt (by omega : k + 1 < n)]
    rw [hcyck]
    simp [B, Equiv.ofBijective_apply, R₂, m₂, S₂, S₁]
  have hbuild_inj : Set.InjOn build (dom : Set _) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hS₁ : t₁.1.1 ∈ Sset := (Finset.mem_product.mp (Finset.mem_product.mp ht₁).1).1
    have hS₂ : t₂.1.1 ∈ Sset := (Finset.mem_product.mp (Finset.mem_product.mp ht₂).1).1
    have hS_eq : t₁.1.1 = t₂.1.1 := by
      ext x
      have hmem : ∀ t (hS : t.1.1 ∈ Sset), x ∈ t.1.1 ↔
          ∃ k : Fin (n - 1), ((build t) ^ (k.val + 1)) z0 = x := by
        intro t hS
        constructor
        · intro hx
          let e₁ := (t.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp hS).2).toEquiv
          refine ⟨t.1.2.symm (e₁.symm ⟨x, hx⟩), ?_⟩
          rw [hbuild_pow_z0 t hS _ (Fin.isLt _)]
          simp [e₁]
        · rintro ⟨⟨k, hk⟩, rfl⟩
          rw [hbuild_pow_z0 t hS k hk]
          exact ((t.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp hS).2).toEquiv _).2
      rw [hmem t₁ hS₁, hmem t₂ hS₂, heq]
    rcases t₁ with ⟨⟨S₁, σ₁⟩, τ₁⟩
    rcases t₂ with ⟨⟨S₂, σ₂⟩, τ₂⟩
    dsimp only at hS_eq
    subst hS_eq
    have hσ_eq : σ₁ = σ₂ := by
      ext ⟨k, hk⟩
      have h1 := hbuild_pow_z0 ((S₁, σ₁), τ₁) hS₁ k hk
      have h2 := hbuild_pow_z0 ((S₁, σ₂), τ₂) hS₂ k hk
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      have h4 := (S₁.orderIsoOfFin (Finset.mem_powersetCard.mp hS₁).2).toEquiv.injective
        (Subtype.ext h3)
      exact congrArg Fin.val h4
    have hτ_eq : τ₁ = τ₂ := by
      ext ⟨k, hk⟩
      have h1 := hbuild_pow_m2 ((S₁, σ₁), τ₁) hS₁ k hk
      have h2 := hbuild_pow_m2 ((S₁, σ₂), τ₂) hS₂ k hk
      dsimp only at h1 h2
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      have h4 := ((insert z0 S₁)ᶜ.erase _ |>.orderIsoOfFin _).toEquiv.injective
        (Subtype.ext h3)
      exact congrArg Fin.val h4
    rw [hσ_eq, hτ_eq]
  rw [← hdom_card, a]
  exact Finset.card_le_card_of_injOn build (fun t ht => hbuild_mem t ht) hbuild_inj

/-! ### Upper bound for prime `p` -/

private lemma card_valid_prime_le (p : ℕ) (hp : p.Prime) :
    a p ≤ Nat.choose (2 * p - 1) (p - 1) * (Nat.factorial (p - 1)) ^ 2 +
      Nat.factorial p + p * (Nat.factorial (p - 1)) ^ 2 * 2 ^ p := by
  classical
  have hp0 : 0 < p := hp.pos
  have h2p : 0 < 2 * p := by omega
  let z0 : Fin (2 * p) := ⟨0, h2p⟩
  let lowSet : Finset (Fin (2 * p)) := Finset.univ.filter (fun i : Fin (2 * p) => i.val < p)
  let highSet : Finset (Fin (2 * p)) := Finset.univ.filter (fun i : Fin (2 * p) => p ≤ i.val)
  have hlow_card : lowSet.card = p := by
    let emb : Fin p ↪ Fin (2 * p) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by
        have := congrArg Fin.val h; exact this)⟩
    have : lowSet = (Finset.univ : Finset (Fin p)).map emb := by
      ext ⟨x, hx⟩
      simp only [lowSet, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ => by cases h; exact hy⟩
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hhigh_card : highSet.card = p := by
    let emb : Fin p ↪ Fin (2 * p) :=
      ⟨fun i => ⟨p + i.val, by omega⟩, fun i j h => Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have : highSet = (Finset.univ : Finset (Fin p)).map emb := by
      ext ⟨x, hx⟩
      simp only [highSet, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h; refine ⟨⟨x - p, by omega⟩, ?_⟩
        apply Fin.ext; change p + (x - p) = x; omega
      · rintro ⟨⟨y, hy⟩, h⟩
        have hval := congrArg Fin.val h; change p + y = x at hval; omega
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let V : Finset (Equiv.Perm (Fin (2 * p))) :=
    Finset.univ.filter (fun σ => ∀ i : Fin (2 * p), i.val < p → (σ ^ p) i = i)
  let moved (σ : Equiv.Perm (Fin (2 * p))) : Finset (Fin (2 * p)) :=
    lowSet.filter (fun i => σ i ≠ i)
  let U (σ : Equiv.Perm (Fin (2 * p))) : Finset (Fin (2 * p)) :=
    (moved σ).biUnion (fun x => orbFinset σ p x)
  let V0 := V.filter (fun σ => moved σ = ∅)
  let V1 := V.filter (fun σ => (moved σ).Nonempty ∧ (U σ).card = p)
  let V2 := V.filter (fun σ => (moved σ).Nonempty ∧ (U σ).card ≠ p)
  have hV_sub : V ⊆ V0 ∪ (V1 ∪ V2) := by
    intro σ hσ
    simp only [V0, V1, V2, Finset.mem_union, Finset.mem_filter]
    by_cases hm : moved σ = ∅
    · exact Or.inl ⟨hσ, hm⟩
    · have hne : (moved σ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hm
      by_cases hc : (U σ).card = p
      · exact Or.inr (Or.inl ⟨hσ, hne, hc⟩)
      · exact Or.inr (Or.inr ⟨hσ, hne, hc⟩)
  -- Bound 1: V0.card ≤ p!
  have hV0 : V0.card ≤ Nat.factorial p := by
    let restrict : Equiv.Perm (Fin (2 * p)) → Equiv.Perm highSet := fun σ =>
      if h : ∀ x : Fin (2 * p), x ∈ highSet ↔ σ x ∈ highSet then
        { toFun := fun x => ⟨σ x.1, (h x.1).mp x.2⟩
          invFun := fun x => ⟨σ.symm x.1, by
            have := (h (σ.symm x.1)).mpr (by simp [x.2]); exact this⟩
          left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) }
      else 1
    have hV0_prop : ∀ σ ∈ V0, ∀ x : Fin (2 * p), x ∈ highSet ↔ σ x ∈ highSet := by
      intro σ hσ
      have hfix : ∀ i : Fin (2 * p), i.val < p → σ i = i := by
        intro i hi
        by_contra hne
        have hmem : i ∈ moved σ := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hne⟩
        rw [(Finset.mem_filter.mp hσ).2] at hmem
        exact Finset.notMem_empty _ hmem
      intro x
      simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_contra hlt
        have h1 : σ (σ x) = σ x := hfix (σ x) (by omega)
        have h2 : σ x = x := σ.injective h1
        omega
      · intro hσx
        by_contra hlt
        have h1 : σ x = x := hfix x (by omega)
        omega
    have hV0_inj : Set.InjOn restrict (V0 : Set _) := by
      intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hp₁ := hV0_prop σ₁ hσ₁
      have hp₂ := hV0_prop σ₂ hσ₂
      ext x
      by_cases hx : x.val < p
      · have hfix₁ : σ₁ x = x := by
          by_contra hne
          have hmem : x ∈ moved σ₁ := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hne⟩
          rw [(Finset.mem_filter.mp hσ₁).2] at hmem; exact Finset.notMem_empty _ hmem
        have hfix₂ : σ₂ x = x := by
          by_contra hne
          have hmem : x ∈ moved σ₂ := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hne⟩
          rw [(Finset.mem_filter.mp hσ₂).2] at hmem; exact Finset.notMem_empty _ hmem
        rw [hfix₁, hfix₂]
      · have hxhigh : x ∈ highSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have h1 : (restrict σ₁ ⟨x, hxhigh⟩).1 = σ₁ x := by
          simp only [restrict, dif_pos hp₁]; rfl
        have h2 : (restrict σ₂ ⟨x, hxhigh⟩).1 = σ₂ x := by
          simp only [restrict, dif_pos hp₂]; rfl
        rw [heq] at h1
        exact congrArg Fin.val (h1.symm.trans h2)
    calc V0.card ≤ (Finset.univ : Finset (Equiv.Perm highSet)).card :=
          Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) hV0_inj
      _ = Nat.factorial p := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hhigh_card]
  -- Helper: number of permutations on a finite set C of card p that are a single p-cycle
  -- Equivalently, a p-cycle starting at c0 is determined by the bijection Fin (p - 1) ≃ C.erase c0
  -- Bound 2: V2.card ≤ C(2p - 1, p - 1) * (p - 1)! ^ 2
  have hV2 : V2.card ≤ Nat.choose (2 * p - 1) (p - 1) * (Nat.factorial (p - 1)) ^ 2 := by
    -- For every σ ∈ V2, U σ must be Finset.univ, partitioned into two p-cycles C₁ = orbFinset σ p z0 and C₂ = C₁ᶜ!
    have hV2_struct : ∀ σ ∈ V2,
        let C₁ := orbFinset σ p z0
        let C₂ := C₁ᶜ
        C₁.card = p ∧ C₂.card = p ∧ z0 ∈ C₁ ∧
        (σ ^ p) z0 = z0 ∧ σ z0 ≠ z0 ∧
        ∀ m ∈ C₂, (σ ^ p) m = m ∧ σ m ≠ m ∧ orbFinset σ p m = C₂ := by
      intro σ hσ
      have hVσ := (Finset.mem_filter.mp hσ).1
      have hvalid := (Finset.mem_filter.mp hVσ).2
      have hne := (Finset.mem_filter.mp hσ).2.1
      have hcard_ne := (Finset.mem_filter.mp hσ).2.2
      obtain ⟨x₁, hx₁⟩ := hne
      have hx₁_low : x₁.val < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
      have hx₁_fix : (σ ^ p) x₁ = x₁ := hvalid x₁ hx₁_low
      have hx₁_ne : σ x₁ ≠ x₁ := (Finset.mem_filter.mp hx₁).2
      have hO₁_card : (orbFinset σ p x₁).card = p := orbFinset_card hp σ hx₁_fix hx₁_ne
      have hO₁_sub : orbFinset σ p x₁ ⊆ U σ := Finset.subset_biUnion_of_mem _ hx₁
      -- Since (U σ).card ≠ p, there must be x₂ ∈ moved σ with x₂ ∉ orbFinset σ p x₁
      have hex₂ : ∃ x₂ ∈ moved σ, x₂ ∉ orbFinset σ p x₁ := by
        by_contra hall
        push Not at hall
        have hU_eq : U σ = orbFinset σ p x₁ := by
          refine Finset.Subset.antisymm ?_ hO₁_sub
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hyx⟩
          have hxm := hall x hx
          have heqo := orbFinset_eq_of_mem hp0 σ hx₁_fix hxm
          rw [heqo] at hyx
          exact hyx
        exact hcard_ne (hU_eq ▸ hO₁_card)
      obtain ⟨x₂, hx₂, hx₂_not⟩ := hex₂
      have hx₂_low : x₂.val < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
      have hx₂_fix : (σ ^ p) x₂ = x₂ := hvalid x₂ hx₂_low
      have hx₂_ne : σ x₂ ≠ x₂ := (Finset.mem_filter.mp hx₂).2
      have hO₂_card : (orbFinset σ p x₂).card = p := orbFinset_card hp σ hx₂_fix hx₂_ne
      have hdisj : Disjoint (orbFinset σ p x₁) (orbFinset σ p x₂) := by
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        have heq1 := orbFinset_eq_of_mem hp0 σ hx₁_fix hy₁
        have heq2 := orbFinset_eq_of_mem hp0 σ hx₂_fix hy₂
        have hx2m : x₂ ∈ orbFinset σ p x₁ := by
          rw [← heq1, heq2]; exact mem_orbFinset_self σ hp0 x₂
        exact hx₂_not hx2m
      have hunion_card : (orbFinset σ p x₁ ∪ orbFinset σ p x₂).card = 2 * p := by
        rw [Finset.card_union_of_disjoint hdisj, hO₁_card, hO₂_card]; omega
      have hunion_univ : orbFinset σ p x₁ ∪ orbFinset σ p x₂ = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hunion_card, Fintype.card_fin])
      have horb_prop : ∀ x, (σ ^ p) x = x → σ x ≠ x →
          ∀ y ∈ orbFinset σ p x, (σ ^ p) y = y ∧ σ y ≠ y := by
        intro x hfx hnx y hy
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← perm_pow_add_apply, add_comm, perm_pow_add_apply, hfx]
        · intro h
          have h1 : (σ ^ k) (σ x) = (σ ^ k) x := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
            exact h
          exact hnx ((σ ^ k).injective h1)
      have hz0_in : z0 ∈ orbFinset σ p x₁ ∪ orbFinset σ p x₂ := by rw [hunion_univ]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hz0_in with hz0 | hz0
      · have hC₁ : orbFinset σ p z0 = orbFinset σ p x₁ := orbFinset_eq_of_mem hp0 σ hx₁_fix hz0
        have hC₂ : (orbFinset σ p z0)ᶜ = orbFinset σ p x₂ := by
          rw [hC₁]; ext y
          simp only [Finset.mem_compl]
          have hyu : y ∈ orbFinset σ p x₁ ∪ orbFinset σ p x₂ := by rw [hunion_univ]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hyu with h1 | h2
          · exact ⟨fun h => absurd h1 h, fun h => absurd h (Finset.disjoint_left.mp hdisj h1)⟩
          · exact ⟨fun _ => h2, fun _ h1 => Finset.disjoint_left.mp hdisj h1 h2⟩
        obtain ⟨h0fix, h0ne⟩ := horb_prop x₁ hx₁_fix hx₁_ne z0 hz0
        refine ⟨hC₁ ▸ hO₁_card, hC₂ ▸ hO₂_card, mem_orbFinset_self σ hp0 z0, h0fix, h0ne, ?_⟩
        intro m hm
        rw [hC₂] at hm ⊢
        obtain ⟨hmfix, hmne⟩ := horb_prop x₂ hx₂_fix hx₂_ne m hm
        exact ⟨hmfix, hmne, orbFinset_eq_of_mem hp0 σ hx₂_fix hm⟩
      · have hC₁ : orbFinset σ p z0 = orbFinset σ p x₂ := orbFinset_eq_of_mem hp0 σ hx₂_fix hz0
        have hC₂ : (orbFinset σ p z0)ᶜ = orbFinset σ p x₁ := by
          rw [hC₁]; ext y
          simp only [Finset.mem_compl]
          have hyu : y ∈ orbFinset σ p x₁ ∪ orbFinset σ p x₂ := by rw [hunion_univ]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hyu with h1 | h2
          · exact ⟨fun _ => h1, fun _ h2 => Finset.disjoint_left.mp hdisj h1 h2⟩
          · exact ⟨fun h => absurd h2 h, fun h => absurd h2 (Finset.disjoint_left.mp hdisj h)⟩
        obtain ⟨h0fix, h0ne⟩ := horb_prop x₂ hx₂_fix hx₂_ne z0 hz0
        refine ⟨hC₁ ▸ hO₂_card, hC₂ ▸ hO₁_card, mem_orbFinset_self σ hp0 z0, h0fix, h0ne, ?_⟩
        intro m hm
        rw [hC₂] at hm ⊢
        obtain ⟨hmfix, hmne⟩ := horb_prop x₁ hx₁_fix hx₁_ne m hm
        exact ⟨hmfix, hmne, orbFinset_eq_of_mem hp0 σ hx₁_fix hm⟩
    -- Partition V2 by S = (orbFinset σ p z0).erase z0 ∈ Sset
    let Sset : Finset (Finset (Fin (2 * p))) := (Finset.univ.erase z0).powersetCard (p - 1)
    have hV2_union : V2 ⊆ Sset.biUnion (fun S => V2.filter (fun σ => (orbFinset σ p z0).erase z0 = S)) := by
      intro σ hσ
      have hst := hV2_struct σ hσ
      refine Finset.mem_biUnion.mpr ⟨(orbFinset σ p z0).erase z0, ?_, Finset.mem_filter.mpr ⟨hσ, rfl⟩⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hst.2.2.1, hst.1]⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
    have hV2_fiber : ∀ S ∈ Sset,
        (V2.filter (fun σ => (orbFinset σ p z0).erase z0 = S)).card ≤ (Nat.factorial (p - 1)) ^ 2 := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      have hz0not : z0 ∉ S := fun hz => (Finset.mem_erase.mp (hSsub hz)).1 rfl
      let C₁ := insert z0 S
      have hC₁card : C₁.card = p := by rw [Finset.card_insert_of_notMem hz0not, hScard]; omega
      let C₂ := C₁ᶜ
      have hC₂card : C₂.card = p := by rw [Finset.card_compl, Fintype.card_fin, hC₁card]; omega
      have hC₂ne : C₂.Nonempty := Finset.card_pos.mp (by rw [hC₂card]; omega)
      let m₂ := C₂.min' hC₂ne
      let R₂ := C₂.erase m₂
      have hR₂card : R₂.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hC₂card]
      let e₁ : Fin (p - 1) ≃ S := (S.orderIsoOfFin hScard).toEquiv
      let e₂ : Fin (p - 1) ≃ R₂ := (R₂.orderIsoOfFin hR₂card).toEquiv
      let F := V2.filter (fun σ => (orbFinset σ p z0).erase z0 = S)
      have hF_prop : ∀ σ ∈ F,
          orbFinset σ p z0 = C₁ ∧ (σ ^ p) z0 = z0 ∧ σ z0 ≠ z0 ∧
          orbFinset σ p m₂ = C₂ ∧ (σ ^ p) m₂ = m₂ ∧ σ m₂ ≠ m₂ := by
        intro σ hσ
        have hσV2 := (Finset.mem_filter.mp hσ).1
        have hSeq := (Finset.mem_filter.mp hσ).2
        have hst := hV2_struct σ hσV2
        have hC₁eq : orbFinset σ p z0 = C₁ := by
          rw [← Finset.insert_erase hst.2.2.1, hSeq]
        have hm₂_mem : m₂ ∈ (orbFinset σ p z0)ᶜ := by
          rw [hC₁eq]; exact Finset.min'_mem _ _
        have hm₂_st := hst.2.2.2.2.2 m₂ hm₂_mem
        have hC₂eq : orbFinset σ p m₂ = C₂ := by rw [hm₂_st.2.2, hC₁eq]
        exact ⟨hC₁eq, hst.2.2.2.1, hst.2.2.2.2.1, hC₂eq, hm₂_st.1, hm₂_st.2.1⟩
      let encS : F → Equiv.Perm (Fin (p - 1)) × Equiv.Perm (Fin (p - 1)) := fun σ =>
        let hpF := hF_prop σ.1 σ.2
        let g₁ : Fin (p - 1) → Fin (p - 1) := fun k =>
          e₁.symm ⟨(σ.1 ^ (k.val + 1)) z0, by
            have hmem : (σ.1 ^ (k.val + 1)) z0 ∈ C₁ := by
              rw [← hpF.1]; exact Finset.mem_image.mpr ⟨k.val + 1, Finset.mem_range.mpr (by omega), rfl⟩
            have hne : (σ.1 ^ (k.val + 1)) z0 ≠ z0 := by
              intro h
              have := prime_orbit_inj hp σ.1 hpF.2.1 hpF.2.2.1 (k.val + 1) 0 (by omega) hp0 (by simpa using h)
              omega
            exact (Finset.mem_insert.mp hmem).resolve_left hne⟩
        have hg₁_inj : Function.Injective g₁ := by
          intro a b hab
          have h1 := congrArg (fun x => (e₁ x).1) hab
          simp only [g₁, Equiv.apply_symm_apply] at h1
          have h2 := prime_orbit_inj hp σ.1 hpF.2.1 hpF.2.2.1
            (a.val + 1) (b.val + 1) (by omega) (by omega) h1
          ext; omega
        let g₂ : Fin (p - 1) → Fin (p - 1) := fun k =>
          e₂.symm ⟨(σ.1 ^ (k.val + 1)) m₂, by
            refine Finset.mem_erase.mpr ⟨?_, by
              rw [← hpF.2.2.2.1]
              exact Finset.mem_image.mpr ⟨k.val + 1, Finset.mem_range.mpr (by omega), rfl⟩⟩
            intro h
            have := prime_orbit_inj hp σ.1 hpF.2.2.2.2.1 hpF.2.2.2.2.2 (k.val + 1) 0 (by omega) hp0 (by simpa using h)
            omega⟩
        have hg₂_inj : Function.Injective g₂ := by
          intro a b hab
          have h1 := congrArg (fun x => (e₂ x).1) hab
          simp only [g₂, Equiv.apply_symm_apply] at h1
          have h2 := prime_orbit_inj hp σ.1 hpF.2.2.2.2.1 hpF.2.2.2.2.2
            (a.val + 1) (b.val + 1) (by omega) (by omega) h1
          ext; omega
        (Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁_inj),
         Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂_inj))
      have hencS_1 : ∀ (σ : F) (k : ℕ) (hk : k < p) (hk0 : k ≠ 0),
          (e₁ ((encS σ).1 ⟨k - 1, by omega⟩)).1 = (σ.1 ^ k) z0 := by
        intro σ k hk hk0
        have hmem : (σ.1 ^ (k - 1 + 1)) z0 ∈ S := by
          have hpF := hF_prop σ.1 σ.2
          have hm : (σ.1 ^ (k - 1 + 1)) z0 ∈ C₁ := by
            rw [← hpF.1]; exact Finset.mem_image.mpr ⟨k - 1 + 1, Finset.mem_range.mpr (by omega), rfl⟩
          have hne : (σ.1 ^ (k - 1 + 1)) z0 ≠ z0 := by
            intro h
            have := prime_orbit_inj hp σ.1 hpF.2.1 hpF.2.2.1 (k - 1 + 1) 0 (by omega) hp0 (by simpa using h)
            omega
          exact (Finset.mem_insert.mp hm).resolve_left hne
        have h : (encS σ).1 ⟨k - 1, by omega⟩ = e₁.symm ⟨(σ.1 ^ (k - 1 + 1)) z0, hmem⟩ := rfl
        rw [h, Equiv.apply_symm_apply]; dsimp only; rw [show k - 1 + 1 = k by omega]
      have hencS_2 : ∀ (σ : F) (k : ℕ) (hk : k < p) (hk0 : k ≠ 0),
          (e₂ ((encS σ).2 ⟨k - 1, by omega⟩)).1 = (σ.1 ^ k) m₂ := by
        intro σ k hk hk0
        have hmem : (σ.1 ^ (k - 1 + 1)) m₂ ∈ R₂ := by
          have hpF := hF_prop σ.1 σ.2
          refine Finset.mem_erase.mpr ⟨?_, by
            rw [← hpF.2.2.2.1]
            exact Finset.mem_image.mpr ⟨k - 1 + 1, Finset.mem_range.mpr (by omega), rfl⟩⟩
          intro h
          have := prime_orbit_inj hp σ.1 hpF.2.2.2.2.1 hpF.2.2.2.2.2 (k - 1 + 1) 0 (by omega) hp0 (by simpa using h)
          omega
        have h : (encS σ).2 ⟨k - 1, by omega⟩ = e₂.symm ⟨(σ.1 ^ (k - 1 + 1)) m₂, hmem⟩ := rfl
        rw [h, Equiv.apply_symm_apply]; dsimp only; rw [show k - 1 + 1 = k by omega]
      have hencS_inj : Function.Injective encS := by
        intro σ₁ σ₂ heq
        have hp₁ := hF_prop σ₁.1 σ₁.2
        have hp₂ := hF_prop σ₂.1 σ₂.2
        have hpow₁ : ∀ k : ℕ, k < p → (σ₁.1 ^ k) z0 = (σ₂.1 ^ k) z0 := by
          intro k hk
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [← hencS_1 σ₁ k hk hk0, ← hencS_1 σ₂ k hk hk0, heq]
        have hpow₂ : ∀ k : ℕ, k < p → (σ₁.1 ^ k) m₂ = (σ₂.1 ^ k) m₂ := by
          intro k hk
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [← hencS_2 σ₁ k hk hk0, ← hencS_2 σ₂ k hk hk0, heq]
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ C₁
        · rw [← hp₁.1] at hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          have h1 : σ₁.1 ((σ₁.1 ^ k) z0) = (σ₁.1 ^ (k + 1)) z0 := by rw [pow_succ', Equiv.Perm.mul_apply]
          have h2 : σ₂.1 ((σ₁.1 ^ k) z0) = (σ₂.1 ^ (k + 1)) z0 := by
            rw [hpow₁ k hk, pow_succ', Equiv.Perm.mul_apply]
          rw [h1, h2]
          by_cases hk1 : k + 1 < p
          · exact congrArg Fin.val (hpow₁ (k + 1) hk1)
          · have : k + 1 = p := by omega
            rw [this, hp₁.2.1, hp₂.2.1]
        · have hx₂ : x ∈ C₂ := Finset.mem_compl.mpr hx
          rw [← hp₁.2.2.2.1] at hx₂
          rcases Finset.mem_image.mp hx₂ with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          have h1 : σ₁.1 ((σ₁.1 ^ k) m₂) = (σ₁.1 ^ (k + 1)) m₂ := by rw [pow_succ', Equiv.Perm.mul_apply]
          have h2 : σ₂.1 ((σ₁.1 ^ k) m₂) = (σ₂.1 ^ (k + 1)) m₂ := by
            rw [hpow₂ k hk, pow_succ', Equiv.Perm.mul_apply]
          rw [h1, h2]
          by_cases hk1 : k + 1 < p
          · exact congrArg Fin.val (hpow₂ (k + 1) hk1)
          · have : k + 1 = p := by omega
            rw [this, hp₁.2.2.2.2.1, hp₂.2.2.2.2.1]
      calc F.card = Fintype.card F := (Fintype.card_coe F).symm
        _ ≤ Fintype.card (Equiv.Perm (Fin (p - 1)) × Equiv.Perm (Fin (p - 1))) :=
            Fintype.card_le_of_injective encS hencS_inj
        _ = (Nat.factorial (p - 1)) ^ 2 := by
            simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]
    calc V2.card ≤ (Sset.biUnion (fun S => V2.filter (fun σ => (orbFinset σ p z0).erase z0 = S))).card :=
          Finset.card_le_card hV2_union
      _ ≤ ∑ S ∈ Sset, (V2.filter (fun σ => (orbFinset σ p z0).erase z0 = S)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ Sset, (Nat.factorial (p - 1)) ^ 2 := Finset.sum_le_sum hV2_fiber
      _ = Nat.choose (2 * p - 1) (p - 1) * (Nat.factorial (p - 1)) ^ 2 := by
          simp only [Sset, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- Bound 3: V1.card ≤ p * (p - 1)! ^ 2 * 2 ^ p
  have hV1 : V1.card ≤ p * (Nat.factorial (p - 1)) ^ 2 * 2 ^ p := by
    -- Partition V1 by C = U σ (which has |C| = p, A = C ∩ lowSet nonempty of card r ∈ [1, p], B = C ∩ highSet of card p - r)
    let pairs := (Finset.Icc 1 p).biUnion fun r =>
      lowSet.powersetCard r ×ˢ highSet.powersetCard (p - r)
    have hV1_union : V1 ⊆ pairs.biUnion (fun ab => V1.filter (fun σ => U σ = ab.1 ∪ ab.2)) := by
      intro σ hσ
      rw [Finset.mem_biUnion]
      have hVσ := (Finset.mem_filter.mp hσ).1
      have hne := (Finset.mem_filter.mp hσ).2.1
      have hUcard := (Finset.mem_filter.mp hσ).2.2
      let A := U σ ∩ lowSet
      let B := U σ ∩ highSet
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxA).2).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxB).2).2
        omega
      have hAB_eq : A ∪ B = U σ := by
        ext x
        simp only [A, B, Finset.mem_union, Finset.mem_inter, lowSet, highSet,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hx : x.val < p
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr ⟨h, by omega⟩
      have hA_ne : A.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        refine ⟨x, Finset.mem_inter.mpr ⟨?_, (Finset.mem_filter.mp hx).1⟩⟩
        exact Finset.mem_biUnion.mpr ⟨x, hx, mem_orbFinset_self σ hp0 x⟩
      have hA_le : A.card ≤ p := by
        calc A.card ≤ (U σ).card := Finset.card_le_card Finset.inter_subset_left
          _ = p := hUcard
      have hB_card : B.card = p - A.card := by
        have := Finset.card_union_of_disjoint hAB_disj
        rw [hAB_eq, hUcard] at this
        omega
      refine ⟨(A, B), ?_, Finset.mem_filter.mpr ⟨hσ, hAB_eq.symm⟩⟩
      refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hA_ne, hA_le⟩, ?_⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hB_card⟩⟩
    -- For each (A, B) ∈ pairs, bound the fiber card by (p - 1)! * A.card!
    have hfiber : ∀ ab ∈ pairs,
        (V1.filter (fun σ => U σ = ab.1 ∪ ab.2)).card ≤
          Nat.factorial (p - 1) * Nat.factorial ab.1.card := by
      intro ⟨A, B⟩ hab
      rcases Finset.mem_biUnion.mp hab with ⟨r, hr, habr⟩
      rw [Finset.mem_Icc] at hr
      rcases Finset.mem_product.mp habr with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
      let C := A ∪ B
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        have h1 := (Finset.mem_filter.mp (hAsub hxA)).2
        have h2 := (Finset.mem_filter.mp (hBsub hxB)).2
        omega
      have hCcard : C.card = p := by
        rw [Finset.card_union_of_disjoint hAB_disj, hAcard, hBcard]; omega
      have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hCcard]; omega)
      let c0 := C.min' hCne
      let R := C.erase c0
      have hRcard : R.card = p - 1 := by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hCcard]
      let H := highSet \ B
      have hHcard : H.card = r := by
        rw [Finset.card_sdiff_of_subset hBsub, hhigh_card, hBcard]; omega
      let eR : Fin (p - 1) ≃ R := (R.orderIsoOfFin hRcard).toEquiv
      let F := V1.filter (fun σ => U σ = C)
      have hF_prop : ∀ σ ∈ F,
          ((σ ^ p) c0 = c0 ∧ σ c0 ≠ c0 ∧ orbFinset σ p c0 = C) ∧
          (∀ x ∈ lowSet \ A, σ x = x) ∧
          (∀ x : Fin (2 * p), x ∈ H ↔ σ x ∈ H) := by
        intro σ hσ
        have hσV1 := (Finset.mem_filter.mp hσ).1
        have hUC : U σ = C := (Finset.mem_filter.mp hσ).2
        have hVσ := (Finset.mem_filter.mp hσV1).1
        have hvalid := (Finset.mem_filter.mp hVσ).2
        obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp hσV1).2.1
        have hx₁_low : x₁.val < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
        have hx₁_fix : (σ ^ p) x₁ = x₁ := hvalid x₁ hx₁_low
        have hx₁_ne : σ x₁ ≠ x₁ := (Finset.mem_filter.mp hx₁).2
        have hO₁_sub : orbFinset σ p x₁ ⊆ C := hUC ▸ Finset.subset_biUnion_of_mem _ hx₁
        have hO₁_eq : orbFinset σ p x₁ = C :=
          Finset.eq_of_subset_of_card_le hO₁_sub (by rw [orbFinset_card hp σ hx₁_fix hx₁_ne, hCcard])
        have hc0_in : c0 ∈ orbFinset σ p x₁ := hO₁_eq.symm ▸ Finset.min'_mem _ _
        rcases Finset.mem_image.mp hc0_in with ⟨k0, _, hk0⟩
        have hc0_fix : (σ ^ p) c0 = c0 := by
          rw [← hk0, ← perm_pow_add_apply, add_comm, perm_pow_add_apply, hx₁_fix]
        have hc0_ne : σ c0 ≠ c0 := by
          intro h
          rw [← hk0] at h
          have h1 : (σ ^ k0) (σ x₁) = (σ ^ k0) x₁ := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
            exact h
          exact hx₁_ne ((σ ^ k0).injective h1)
        have hc0_orb : orbFinset σ p c0 = C := by
          rw [orbFinset_eq_of_mem hp0 σ hx₁_fix hc0_in, hO₁_eq]
        have hlow_fix : ∀ x ∈ lowSet \ A, σ x = x := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxlow, hxnotA⟩
          by_contra hne
          have hxm : x ∈ moved σ := Finset.mem_filter.mpr ⟨hxlow, hne⟩
          have hxC : x ∈ C := hUC ▸ Finset.mem_biUnion.mpr ⟨x, hxm, mem_orbFinset_self σ hp0 x⟩
          rcases Finset.mem_union.mp hxC with hxA | hxB
          · exact hxnotA hxA
          · have h1 := (Finset.mem_filter.mp hxlow).2
            have h2 := (Finset.mem_filter.mp (hBsub hxB)).2
            omega
        have hC_inv : ∀ x, x ∈ C ↔ σ x ∈ C := by
          intro x
          constructor
          · intro hx
            rw [← hc0_orb] at hx ⊢
            exact orbFinset_mem_apply hp0 σ hc0_fix hx
          · intro hσx
            -- Since σ is injective and maps C into C, C.image σ = C
            have hsub : C.image σ ⊆ C := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
              rw [← hc0_orb] at hz ⊢
              exact orbFinset_mem_apply hp0 σ hc0_fix hz
            have heq : C.image σ = C :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ σ.injective])
            rw [← heq] at hσx
            rcases Finset.mem_image.mp hσx with ⟨z, hz, hzx⟩
            exact (σ.injective hzx) ▸ hz
        have hH_inv : ∀ x, x ∈ H ↔ σ x ∈ H := by
          have hH_char : ∀ x, x ∈ H ↔ x ∉ C ∧ x ∉ lowSet \ A := by
            intro x
            simp only [H, C, Finset.mem_sdiff, Finset.mem_union, lowSet, highSet,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hge, hnotB⟩
              refine ⟨?_, fun ⟨hlt, _⟩ => by omega⟩
              rintro (hxA | hxB)
              · have := (Finset.mem_filter.mp (hAsub hxA)).2; omega
              · exact hnotB hxB
            · intro ⟨hnotC, hnotL⟩
              push Not at hnotC hnotL
              by_cases hlt : x.val < p
              · exfalso; exact hnotC.1 (hnotL hlt)
              · exact ⟨by omega, hnotC.2⟩
          have hL_inv : ∀ x, x ∈ lowSet \ A ↔ σ x ∈ lowSet \ A := by
            intro x
            constructor
            · intro hx; rw [hlow_fix x hx]; exact hx
            · intro hσx
              have h1 := hlow_fix (σ x) hσx
              have h2 : σ x = x := σ.injective h1
              exact h2 ▸ hσx
          intro x
          rw [hH_char x, hH_char (σ x), hC_inv x, hL_inv x]
        exact ⟨⟨hc0_fix, hc0_ne, hc0_orb⟩, hlow_fix, hH_inv⟩
      let encF : F → Equiv.Perm (Fin (p - 1)) × Equiv.Perm H := fun σ =>
        let hpF := hF_prop σ.1 σ.2
        let g : Fin (p - 1) → Fin (p - 1) := fun k =>
          eR.symm ⟨(σ.1 ^ (k.val + 1)) c0, by
            refine Finset.mem_erase.mpr ⟨?_, by
              rw [← hpF.1.2.2]
              exact Finset.mem_image.mpr ⟨k.val + 1, Finset.mem_range.mpr (by omega), rfl⟩⟩
            intro h
            have := prime_orbit_inj hp σ.1 hpF.1.1 hpF.1.2.1 (k.val + 1) 0 (by omega) hp0 (by simpa using h)
            omega⟩
        have hg_inj : Function.Injective g := by
          intro a b hab
          have h1 := congrArg (fun x => (eR x).1) hab
          simp only [g, Equiv.apply_symm_apply] at h1
          have h2 := prime_orbit_inj hp σ.1 hpF.1.1 hpF.1.2.1
            (a.val + 1) (b.val + 1) (by omega) (by omega) h1
          ext; omega
        let τH : Equiv.Perm H :=
          { toFun := fun x => ⟨σ.1 x.1, (hpF.2.2 x.1).mp x.2⟩
            invFun := fun x => ⟨σ.1.symm x.1, (hpF.2.2 (σ.1.symm x.1)).mpr (by simp [x.2])⟩
            left_inv := fun x => Subtype.ext (σ.1.symm_apply_apply x.1)
            right_inv := fun x => Subtype.ext (σ.1.apply_symm_apply x.1) }
        (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), τH)
      have hencF_1 : ∀ (σ : F) (k : ℕ) (hk : k < p) (hk0 : k ≠ 0),
          (eR ((encF σ).1 ⟨k - 1, by omega⟩)).1 = (σ.1 ^ k) c0 := by
        intro σ k hk hk0
        have hmem : (σ.1 ^ (k - 1 + 1)) c0 ∈ R := by
          have hpF := hF_prop σ.1 σ.2
          refine Finset.mem_erase.mpr ⟨?_, by
            rw [← hpF.1.2.2]
            exact Finset.mem_image.mpr ⟨k - 1 + 1, Finset.mem_range.mpr (by omega), rfl⟩⟩
          intro h
          have := prime_orbit_inj hp σ.1 hpF.1.1 hpF.1.2.1 (k - 1 + 1) 0 (by omega) hp0 (by simpa using h)
          omega
        have h : (encF σ).1 ⟨k - 1, by omega⟩ = eR.symm ⟨(σ.1 ^ (k - 1 + 1)) c0, hmem⟩ := rfl
        rw [h, Equiv.apply_symm_apply]; dsimp only; rw [show k - 1 + 1 = k by omega]
      have hencF_2 : ∀ (σ : F) (x : H),
          ((encF σ).2 x).1 = σ.1 x.1 := by
        intro σ x
        rfl
      have hencF_inj : Function.Injective encF := by
        intro σ₁ σ₂ heq
        have hp₁ := hF_prop σ₁.1 σ₁.2
        have hp₂ := hF_prop σ₂.1 σ₂.2
        have hpow_eq : ∀ k : ℕ, k < p → (σ₁.1 ^ k) c0 = (σ₂.1 ^ k) c0 := by
          intro k hk
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [← hencF_1 σ₁ k hk hk0, ← hencF_1 σ₂ k hk hk0, heq]
        apply Subtype.ext
        ext x
        by_cases hxC : x ∈ C
        · rw [← hp₁.1.2.2] at hxC
          rcases Finset.mem_image.mp hxC with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          have h1 : σ₁.1 ((σ₁.1 ^ k) c0) = (σ₁.1 ^ (k + 1)) c0 := by rw [pow_succ', Equiv.Perm.mul_apply]
          have h2 : σ₂.1 ((σ₁.1 ^ k) c0) = (σ₂.1 ^ (k + 1)) c0 := by
            rw [hpow_eq k hk, pow_succ', Equiv.Perm.mul_apply]
          rw [h1, h2]
          by_cases hk1 : k + 1 < p
          · exact congrArg Fin.val (hpow_eq (k + 1) hk1)
          · have : k + 1 = p := by omega
            rw [this, hp₁.1.1, hp₂.1.1]
        · by_cases hxL : x ∈ lowSet \ A
          · rw [hp₁.2.1 x hxL, hp₂.2.1 x hxL]
          · have hxH : x ∈ H := by
              simp only [H, C, Finset.mem_sdiff, Finset.mem_union, lowSet, highSet,
                Finset.mem_filter, Finset.mem_univ, true_and] at hxC hxL ⊢
              push Not at hxC hxL
              by_cases hlt : x.val < p
              · exfalso; exact hxC.1 (hxL hlt)
              · exact ⟨by omega, hxC.2⟩
            have h1 : σ₁.1 x = σ₂.1 x := by
              rw [← hencF_2 σ₁ ⟨x, hxH⟩, ← hencF_2 σ₂ ⟨x, hxH⟩, heq]
            exact congrArg Fin.val h1
      calc F.card = Fintype.card F := (Fintype.card_coe F).symm
        _ ≤ Fintype.card (Equiv.Perm (Fin (p - 1)) × Equiv.Perm H) :=
            Fintype.card_le_of_injective encF hencF_inj
        _ = Nat.factorial (p - 1) * Nat.factorial A.card := by
            rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
              Fintype.card_fin, Fintype.card_coe, hHcard, hAcard]
    have hV1_sum : V1.card ≤ ∑ r ∈ Finset.Icc 1 p,
        Nat.choose p r * Nat.choose p (p - r) * (Nat.factorial (p - 1) * Nat.factorial r) := by
      calc V1.card ≤ (pairs.biUnion (fun ab => V1.filter (fun σ => U σ = ab.1 ∪ ab.2))).card :=
            Finset.card_le_card hV1_union
        _ ≤ ∑ ab ∈ pairs, (V1.filter (fun σ => U σ = ab.1 ∪ ab.2)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ ab ∈ pairs, (Nat.factorial (p - 1) * Nat.factorial ab.1.card) :=
            Finset.sum_le_sum hfiber
        _ = ∑ r ∈ Finset.Icc 1 p,
              ∑ ab ∈ lowSet.powersetCard r ×ˢ highSet.powersetCard (p - r),
                (Nat.factorial (p - 1) * Nat.factorial ab.1.card) := by
            refine Finset.sum_biUnion fun r₁ _ r₂ _ hne => ?_
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro ab hab₁ hab₂
            have h1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₁).1).2
            have h2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hab₂).1).2
            exact hne (h1.symm.trans h2)
        _ = ∑ r ∈ Finset.Icc 1 p,
              Nat.choose p r * Nat.choose p (p - r) * (Nat.factorial (p - 1) * Nat.factorial r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hconst : ∀ ab ∈ lowSet.powersetCard r ×ˢ highSet.powersetCard (p - r),
                Nat.factorial (p - 1) * Nat.factorial ab.1.card =
                  Nat.factorial (p - 1) * Nat.factorial r := by
              intro ab hab
              rw [(Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).1).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_product,
              Finset.card_powersetCard, Finset.card_powersetCard, hlow_card, hhigh_card]
    have hterm_le : ∀ r ∈ Finset.Icc 1 p,
        Nat.choose p r * Nat.choose p (p - r) * (Nat.factorial (p - 1) * Nat.factorial r) ≤
          Nat.choose p r * (p * (Nat.factorial (p - 1)) ^ 2) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hsym : Nat.choose p (p - r) = Nat.choose p r := Nat.choose_symm hr.2
      have hdesc : Nat.choose p r * Nat.factorial r ≤ Nat.factorial p := by
        have h := Nat.choose_mul_factorial_mul_factorial hr.2
        have hpos : 1 ≤ Nat.factorial (p - r) := Nat.factorial_pos _
        nlinarith
      have hpf : Nat.factorial p = p * Nat.factorial (p - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        rw [hm, Nat.factorial_succ, Nat.succ_sub_one]
      rw [hsym]
      calc Nat.choose p r * Nat.choose p r * (Nat.factorial (p - 1) * Nat.factorial r)
          = Nat.choose p r * (Nat.factorial (p - 1) * (Nat.choose p r * Nat.factorial r)) := by ring
        _ ≤ Nat.choose p r * (Nat.factorial (p - 1) * Nat.factorial p) := by
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdesc)
        _ = Nat.choose p r * (p * (Nat.factorial (p - 1)) ^ 2) := by rw [hpf]; ring
    calc V1.card ≤ ∑ r ∈ Finset.Icc 1 p,
            Nat.choose p r * (p * (Nat.factorial (p - 1)) ^ 2) :=
          hV1_sum.trans (Finset.sum_le_sum hterm_le)
      _ = (∑ r ∈ Finset.Icc 1 p, Nat.choose p r) * (p * (Nat.factorial (p - 1)) ^ 2) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ r ∈ Finset.range (p + 1), Nat.choose p r) * (p * (Nat.factorial (p - 1)) ^ 2) := by
          refine Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset ?_)
          intro r hr; rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
      _ = p * (Nat.factorial (p - 1)) ^ 2 * 2 ^ p := by
          rw [Nat.sum_range_choose, mul_comm]
  -- Combine V0, V1, V2
  have hcard : V.card ≤ V0.card + V1.card + V2.card := by
    calc V.card ≤ (V0 ∪ (V1 ∪ V2)).card := Finset.card_le_card hV_sub
      _ ≤ V0.card + (V1 ∪ V2).card := Finset.card_union_le _ _
      _ ≤ V0.card + (V1.card + V2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = V0.card + V1.card + V2.card := by omega
  change V.card ≤ _
  omega

/-! ### Stirling asymptotic for central binomial coefficient -/

private lemma central_binom_eq_stirling (n : ℕ) (hn : 1 ≤ n) :
    2 * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) * Real.sqrt n =
      2 * (Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hch : (Nat.choose (2 * n) n : ℝ) * ((Nat.factorial n : ℝ) ^ 2) =
      (Nat.factorial (2 * n) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at h
    have hc : ((Nat.choose (2 * n) n * Nat.factorial n * Nat.factorial n : ℕ) : ℝ) =
        ((Nat.factorial (2 * n) : ℕ) : ℝ) := congrArg Nat.cast h
    push_cast at hc
    linarith
  have hch_eq : (Nat.choose (2 * n) n : ℝ) =
      (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) :=
    eq_div_of_mul_eq (by positivity) hch
  rw [hch_eq, Stirling.stirlingSeq, Stirling.stirlingSeq]
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hsq1 : Real.sqrt (2 * (2 * n : ℕ) : ℝ) = 2 * Real.sqrt n := by
    push_cast
    rw [show (2 : ℝ) * (2 * (n : ℝ)) = 2 ^ 2 * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  have hpow2n : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
    push_cast
    rw [mul_div_assoc, mul_pow, pow_mul]
    norm_num
  have hpow_sq : (((n : ℝ) / Real.exp 1) ^ n) ^ 2 = ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
    rw [← pow_mul, mul_comm]
  have hden_sq : ((Nat.factorial n : ℝ) / (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)) ^ 2 =
      (Nat.factorial n : ℝ) ^ 2 / ((2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ (2 * n)) := by
    rw [div_pow, mul_pow, hsq2, hpow_sq]
  rw [hsq1, hpow2n, hden_sq]
  have hne1 : ((n : ℝ) / Real.exp 1) ^ (2 * n) ≠ 0 := by positivity
  have hne2 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hne3 : Real.sqrt n ≠ 0 := by positivity
  field_simp [hfn.ne', hn0.ne', hne1, hne2, hne3]
  nlinarith [hsqn]

private lemma tendsto_central_binom :
    Tendsto (fun n : ℕ => 2 * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) * Real.sqrt n)
      atTop (nhds (2 / Real.sqrt Real.pi)) := by
  have h2n : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) atTop
      (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hsq : Tendsto (fun n : ℕ => (Stirling.stirlingSeq n) ^ 2) atTop
      (nhds ((Real.sqrt Real.pi) ^ 2)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdiv : Tendsto (fun n : ℕ =>
      2 * (Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2)) atTop
      (nhds (2 * (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2))) :=
    (h2n.div hsq (by positivity)).const_mul 2
  have hlim : 2 * (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2) = 2 / Real.sqrt Real.pi := by
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    have hne : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hne]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (central_binom_eq_stirling n hn).symm

private lemma tendsto_err_zero :
    Tendsto (fun n : ℕ => (4 * (n : ℝ) * Real.sqrt n) / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa [one_div, inv_pow, div_eq_mul_inv] using
      tendsto_pow_const_mul_const_pow_of_lt_one (2 : ℕ) (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hup : Tendsto (fun n : ℕ => (4 * (n : ℝ) ^ 2) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    have h4 := hbase.const_mul (4 : ℝ)
    rw [mul_zero] at h4
    refine h4.congr fun n => ?_
    ring
  refine squeeze_zero (f := fun n : ℕ => (4 * (n : ℝ) * Real.sqrt n) / (2 : ℝ) ^ n)
    (fun n => by positivity) ?_ hup
  intro n
  have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    by_cases hn : n = 0
    · subst hn; simp
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact div_le_div_of_nonneg_right (by nlinarith) h2pos.le

private lemma ratio_ge (n : ℕ) (hn : 1 ≤ n) :
    2 * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) * Real.sqrt n ≤ ratio n := by
  have h1 : ((Nat.choose (2 * n - 1) (n - 1) * (Nat.factorial (n - 1)) ^ 2 : ℕ) : ℝ) ≤
      (a n : ℝ) := by exact_mod_cast card_valid_ge n hn
  push_cast at h1
  have h2 : 2 * (Nat.choose (2 * n - 1) (n - 1) : ℝ) = (Nat.choose (2 * n) n : ℝ) := by
    exact_mod_cast two_mul_choose_pred n hn
  have hfn : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have h4 : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one, pow_succ']
  have hden : (0 : ℝ) < ((Nat.factorial (n - 1) : ℝ) ^ 2 * (4 : ℝ) ^ (n - 1) / Real.sqrt n) := by
    positivity
  unfold ratio
  rw [le_div_iff₀ hden]
  have hlhs : 2 * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) * Real.sqrt n *
      ((Nat.factorial (n - 1) : ℝ) ^ 2 * (4 : ℝ) ^ (n - 1) / Real.sqrt n) =
      (Nat.choose (2 * n - 1) (n - 1) : ℝ) * (Nat.factorial (n - 1) : ℝ) ^ 2 := by
    rw [h4, ← h2]
    have h4p : (4 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hsq.ne', h4p]; ring
  linarith

private lemma ratio_prime_le (p : ℕ) (hp : p.Prime) :
    ratio p ≤ 2 * ((Nat.choose (2 * p) p : ℝ) / (4 : ℝ) ^ p) * Real.sqrt p +
      2 * ((4 * (p : ℝ) * Real.sqrt p) / (2 : ℝ) ^ p) := by
  have hp1 : 1 ≤ p := hp.one_le
  have h1 : (a p : ℝ) ≤
      (Nat.choose (2 * p - 1) (p - 1) : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 +
      (Nat.factorial p : ℝ) +
      (p : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 * (2 : ℝ) ^ p := by
    exact_mod_cast card_valid_prime_le p hp
  have h2 : 2 * (Nat.choose (2 * p - 1) (p - 1) : ℝ) = (Nat.choose (2 * p) p : ℝ) := by
    exact_mod_cast two_mul_choose_pred p hp1
  have hfp : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [hm, Nat.factorial_succ, Nat.succ_sub_one]; push_cast; ring
  have hfn : (1 : ℝ) ≤ (Nat.factorial (p - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 1)
  have h2p_ge : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have hfp_le : (Nat.factorial p : ℝ) ≤ (p : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 * (2 : ℝ) ^ p := by
    rw [hfp]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hsq_le : (Nat.factorial (p - 1) : ℝ) ≤ (Nat.factorial (p - 1) : ℝ) ^ 2 := by nlinarith
    have hmul1 : (p : ℝ) * (Nat.factorial (p - 1) : ℝ) ≤ (p : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le hp0
    nlinarith
  have hcomb : (a p : ℝ) ≤
      (Nat.choose (2 * p - 1) (p - 1) : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 +
      2 * ((p : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 * (2 : ℝ) ^ p) := by linarith
  have hsq : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have h4 : (4 : ℝ) ^ p = 4 * (4 : ℝ) ^ (p - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [hm, Nat.succ_sub_one, pow_succ']
  have h42 : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [← mul_pow]; norm_num
  have hden : (0 : ℝ) < ((Nat.factorial (p - 1) : ℝ) ^ 2 * (4 : ℝ) ^ (p - 1) / Real.sqrt p) := by
    positivity
  unfold ratio
  rw [div_le_iff₀ hden]
  have hrhs : (2 * ((Nat.choose (2 * p) p : ℝ) / (4 : ℝ) ^ p) * Real.sqrt p +
      2 * ((4 * (p : ℝ) * Real.sqrt p) / (2 : ℝ) ^ p)) *
      ((Nat.factorial (p - 1) : ℝ) ^ 2 * (4 : ℝ) ^ (p - 1) / Real.sqrt p) =
      (Nat.choose (2 * p - 1) (p - 1) : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 +
      2 * ((p : ℝ) * (Nat.factorial (p - 1) : ℝ) ^ 2 * (2 : ℝ) ^ p) := by
    have h4p : (4 : ℝ) ^ (p - 1) ≠ 0 := by positivity
    have h2p' : (2 : ℝ) ^ p ≠ 0 := by positivity
    have h4eq : 4 * (4 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by rw [← h4, h42]
    rw [add_mul]
    congr 1
    · rw [h4, ← h2]; field_simp [hsq.ne', h4p]; ring
    · field_simp [hsq.ne', h2p']
      nlinarith [h4eq]
  linarith

end OMA.P_oeis_a246073

theorem OMA.solution : type_of% @OMA.S_oeis_a246073.main := by
  refine ⟨2 / Real.sqrt Real.pi, ?_, ?_, ?_, ?_⟩
  · have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hsq : Real.sqrt Real.pi < 2 / 1.128 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [show (3.1416 : ℝ) < (2 / 1.128) ^ 2 by norm_num]
    have hpos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [le_div_iff₀ hpos]
    linarith
  · have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have hsq : 2 / 1.129 < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [show (2 / 1.129 : ℝ) ^ 2 < 3.1415 by norm_num]
    have hpos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_lt_iff₀ hpos]
    linarith
  · intro ε hε
    have h1 := OMA.P_oeis_a246073.tendsto_central_binom.eventually
      (Ioi_mem_nhds (by linarith : 2 / Real.sqrt Real.pi - ε < 2 / Real.sqrt Real.pi))
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn hge
    exact lt_of_lt_of_le hn (OMA.P_oeis_a246073.ratio_ge n hge)
  · intro ε hε
    have hsum : Filter.Tendsto (fun n : ℕ =>
        2 * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) * Real.sqrt n +
        2 * ((4 * (n : ℝ) * Real.sqrt n) / (2 : ℝ) ^ n)) Filter.atTop
        (nhds (2 / Real.sqrt Real.pi + 2 * 0)) :=
      OMA.P_oeis_a246073.tendsto_central_binom.add
        (OMA.P_oeis_a246073.tendsto_err_zero.const_mul 2)
    rw [mul_zero, add_zero] at hsum
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hsum.eventually (Iio_mem_nhds (by linarith : 2 / Real.sqrt Real.pi < 2 / Real.sqrt Real.pi + ε)))
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max N M)
    refine ⟨p, le_trans (le_max_right _ _) hpge, ?_⟩
    exact lt_of_le_of_lt (OMA.P_oeis_a246073.ratio_prime_le p hp)
      (hN p (le_trans (le_max_left _ _) hpge))
