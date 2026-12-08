import OMAStatements.S_mo_339345

open OMA.S_mo_339345

namespace B339

abbrev M2 := Multiplicative (ZMod 2)

abbrev G (n : ℕ) := HyperOct n

lemma M2_sq (x : M2) : x * x = 1 := by
  revert x; decide

lemma M2_inv (x : M2) : x⁻¹ = x := by
  revert x; decide

lemma M2_mul_eq_one {x y : M2} (h : x * y = 1) : x = y := by
  revert x y; decide

lemma act_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Sgn n) (i : Fin n) :
    permAct n σ v i = v (σ⁻¹ i) := rfl

def pr {n : ℕ} (v : Sgn n) : M2 := ∏ i, v i

lemma pr_mul {n : ℕ} (v w : Sgn n) : pr (v * w) = pr v * pr w := by
  simp [pr, Finset.prod_mul_distrib]

lemma pr_one {n : ℕ} : pr (1 : Sgn n) = 1 := by simp [pr]

lemma pr_inv {n : ℕ} (v : Sgn n) : pr v⁻¹ = pr v := by
  simp [pr, M2_inv]

lemma pr_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Sgn n) : pr (permAct n σ v) = pr v := by
  simp only [pr, act_apply]
  exact Equiv.prod_comp σ⁻¹ v

def aHom (n : ℕ) : G n →* M2 where
  toFun x := pr x.left
  map_one' := by simp [pr_one]
  map_mul' x y := by simp [pr_mul, pr_act]

lemma aHom_apply {n : ℕ} (x : G n) : aHom n x = pr x.left := rfl

def toM : ℤˣ →* M2 where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      decide

def sgHom (n : ℕ) : G n →* ℤˣ := Equiv.Perm.sign.comp SemidirectProduct.rightHom

lemma sgHom_apply {n : ℕ} (x : G n) : sgHom n x = Equiv.Perm.sign x.right := rfl

def e {n : ℕ} (i : Fin n) : Sgn n := Pi.mulSingle i (Multiplicative.ofAdd 1)

lemma e_sq {n : ℕ} (i : Fin n) : e i * e i = 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [e, M2_sq]
  · simp [e, h]

lemma e_inv {n : ℕ} (i : Fin n) : (e i)⁻¹ = e i := by
  rw [inv_eq_iff_mul_eq_one, e_sq]

lemma act_e {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : permAct n σ (e i) = e (σ i) := by
  funext j
  rw [act_apply]
  by_cases h : j = σ i
  · subst h; simp [e]
  · have : σ⁻¹ j ≠ i := fun h' => h (by rw [← h']; simp)
    unfold e
    rw [Pi.mulSingle_eq_of_ne this, Pi.mulSingle_eq_of_ne h]

lemma pr_e {n : ℕ} (i : Fin n) : pr (e i) = Multiplicative.ofAdd 1 := by
  simp [pr, e]

def zc (n : ℕ) : Sgn n := fun _ => Multiplicative.ofAdd 1

def zt (n : ℕ) : G n := ⟨zc n, 1⟩

lemma zt_sq (n : ℕ) : zt n * zt n = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext i; simp [zt, zc, M2_sq]
  · simp [zt]

def H (n : ℕ) : Fin 9 → Subgroup (G n)
  | 0 => ⊥
  | 1 => Subgroup.zpowers (zt n)
  | 2 => (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)).ker ⊓ (aHom n).ker
  | 3 => (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)).ker
  | 4 => (aHom n).ker ⊓ (sgHom n).ker
  | 5 => (sgHom n).ker
  | 6 => (aHom n).ker
  | 7 => MonoidHom.eqLocus (aHom n) (toM.comp (sgHom n))
  | 8 => ⊤

lemma mem_H1 {n : ℕ} (x : G n) : x ∈ H n 1 ↔ x = 1 ∨ x = zt n := by
  show x ∈ Subgroup.zpowers (zt n) ↔ _
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨q, hq | hq⟩ := Int.even_or_odd' k
    · left
      rw [hq, zpow_mul]
      have : zt n ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact zt_sq n
      rw [this, one_zpow]
    · right
      rw [hq, zpow_add, zpow_mul]
      have : zt n ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact zt_sq n
      rw [this, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

lemma mem_H2 {n : ℕ} (x : G n) : x ∈ H n 2 ↔ x.right = 1 ∧ pr x.left = 1 := by
  simp [H, Subgroup.mem_inf, MonoidHom.mem_ker, aHom_apply]

lemma mem_H3 {n : ℕ} (x : G n) : x ∈ H n 3 ↔ x.right = 1 := by
  simp [H, MonoidHom.mem_ker]

lemma mem_H4 {n : ℕ} (x : G n) :
    x ∈ H n 4 ↔ pr x.left = 1 ∧ Equiv.Perm.sign x.right = 1 := by
  simp [H, Subgroup.mem_inf, MonoidHom.mem_ker, aHom_apply, sgHom_apply]

lemma mem_H5 {n : ℕ} (x : G n) : x ∈ H n 5 ↔ Equiv.Perm.sign x.right = 1 := by
  simp [H, MonoidHom.mem_ker, sgHom_apply]

lemma mem_H6 {n : ℕ} (x : G n) : x ∈ H n 6 ↔ pr x.left = 1 := by
  simp [H, MonoidHom.mem_ker, aHom_apply]

lemma mem_H7 {n : ℕ} (x : G n) :
    x ∈ H n 7 ↔ pr x.left = toM (Equiv.Perm.sign x.right) := by
  show aHom n x = (toM.comp (sgHom n)) x ↔ _
  exact Iff.rfl

lemma mem_H8 {n : ℕ} (x : G n) : x ∈ H n 8 := by
  simp [H]

lemma mem_H0 {n : ℕ} (x : G n) : x ∈ H n 0 ↔ x = 1 := by
  simp [H]


lemma M2_ne {x y : M2} (h : x ≠ y) : x * y = Multiplicative.ofAdd 1 := by
  revert x y; decide

lemma M2_ne_one {x : M2} (h : x ≠ 1) : x = Multiplicative.ofAdd 1 := by
  revert x; decide

lemma M2_g_ne_one : (Multiplicative.ofAdd 1 : M2) ≠ 1 := by decide

lemma M2_pow4 (x : M2) : x ^ 4 = 1 := by
  revert x; decide

lemma sgn_sq {n : ℕ} (u : Sgn n) : u * u = 1 := by
  funext i; simp [M2_sq]

lemma act_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (u w : Sgn n) :
    permAct n σ (u * w) = permAct n σ u * permAct n σ w := map_mul _ _ _

lemma e_same {n : ℕ} (i : Fin n) : e i i = Multiplicative.ofAdd 1 := by simp [e]

lemma e_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : e i j = 1 := by
  simp [e, h]

section normal
variable {n : ℕ} (N : Subgroup (G n)) [N.Normal]

lemma T_act {u : Sgn n} (h : (SemidirectProduct.inl u : G n) ∈ N) (σ : Equiv.Perm (Fin n)) :
    (SemidirectProduct.inl (permAct n σ u) : G n) ∈ N := by
  rw [SemidirectProduct.inl_aut, map_inv]
  exact Subgroup.Normal.conj_mem ‹_› _ h _

omit [N.Normal] in
lemma T_mul {u w : Sgn n} (hu : (SemidirectProduct.inl u : G n) ∈ N)
    (hw : (SemidirectProduct.inl w : G n) ∈ N) : (SemidirectProduct.inl (u * w) : G n) ∈ N := by
  rw [map_mul]; exact N.mul_mem hu hw

lemma T_pair {u : Sgn n} (hu : (SemidirectProduct.inl u : G n) ∈ N) {i j : Fin n}
    (hij : u i ≠ u j) : (SemidirectProduct.inl (e i * e j) : G n) ∈ N := by
  have h1 := T_mul N hu (T_act N hu (Equiv.swap i j))
  convert h1 using 2
  funext k
  rw [Pi.mul_apply, Pi.mul_apply, act_apply, Equiv.swap_inv]
  by_cases hki : k = i
  · subst hki
    have hkj : k ≠ j := fun h => hij (by rw [h])
    rw [Equiv.swap_apply_left, e_same, e_ne hkj, mul_one, M2_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      rw [Equiv.swap_apply_right, e_same, e_ne hki, one_mul, mul_comm, M2_ne hij]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, M2_sq, e_ne hki, e_ne hkj, mul_one]

lemma T_pairs_all {i j : Fin n} (hij : i ≠ j)
    (h : (SemidirectProduct.inl (e i * e j) : G n) ∈ N) :
    ∀ a b : Fin n, (SemidirectProduct.inl (e a * e b) : G n) ∈ N := by
  have step : ∀ k : Fin n, (SemidirectProduct.inl (e i * e k) : G n) ∈ N := by
    intro k
    by_cases hki : k = i
    · subst hki; rw [e_sq, map_one]; exact N.one_mem
    · by_cases hkj : k = j
      · subst hkj; exact h
      · have := T_act N h (Equiv.swap j k)
        rw [act_mul, act_e, act_e, Equiv.swap_apply_of_ne_of_ne hij (fun h' => hki h'.symm),
          Equiv.swap_apply_left] at this
        exact this
  intro a b
  have : e a * e b = (e i * e a) * (e i * e b) := by
    rw [mul_mul_mul_comm, e_sq, one_mul]
  rw [this]
  exact T_mul N (step a) (step b)

omit [N.Normal] in
lemma E_sub (i0 : Fin n) (hp : ∀ a b : Fin n, (SemidirectProduct.inl (e a * e b) : G n) ∈ N) :
    ∀ u : Sgn n, pr u = 1 → (SemidirectProduct.inl u : G n) ∈ N := by
  have key : ∀ s : Finset (Fin n), ∀ u : Sgn n, (∀ i, i ∉ s → u i = 1) →
      (SemidirectProduct.inl (if pr u = 1 then u else u * e i0) : G n) ∈ N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      have : u = 1 := funext fun i => hu i (Finset.notMem_empty i)
      subst this
      rw [pr_one, if_pos rfl, map_one]
      exact N.one_mem
    | insert a s ha ih =>
      intro u hu
      obtain ⟨u', hu'⟩ : ∃ u' : Sgn n, u' = Function.update u a 1 := ⟨_, rfl⟩
      have hsupp : ∀ i, i ∉ s → u' i = 1 := by
        intro i hi
        by_cases hia : i = a
        · subst hia; simp [hu']
        · rw [hu', Function.update_of_ne hia]
          exact hu i (by simp [hia, hi])
      have ih' := ih u' hsupp
      by_cases hua : u a = 1
      · have : u' = u := by
          funext i
          by_cases hia : i = a
          · subst hia; simp [hu', hua]
          · simp [hu', hia]
        rw [this] at ih'; exact ih'
      · have hg : u a = Multiplicative.ofAdd 1 := M2_ne_one hua
        have hdec : u = u' * e a := by
          funext i
          by_cases hia : i = a
          · subst hia; simp [hu', e_same, hg]
          · simp [hu', hia, e_ne hia]
        have hpr : pr u = pr u' * Multiplicative.ofAdd 1 := by rw [hdec, pr_mul, pr_e]
        by_cases hp1 : pr u' = 1
        · have hpu : pr u ≠ 1 := by rw [hpr, hp1, one_mul]; exact M2_g_ne_one
          rw [if_neg hpu]
          rw [if_pos hp1] at ih'
          have : u * e i0 = u' * (e a * e i0) := by rw [hdec, mul_assoc]
          rw [this]; exact T_mul N ih' (hp a i0)
        · have hpg : pr u' = Multiplicative.ofAdd 1 := M2_ne_one hp1
          have hpu : pr u = 1 := by rw [hpr, hpg, M2_sq]
          rw [if_pos hpu]
          rw [if_neg hp1] at ih'
          have : u = u' * e i0 * (e i0 * e a) := by
            rw [mul_assoc, ← mul_assoc (e i0), e_sq, one_mul, hdec.symm]
          rw [this]; exact T_mul N ih' (hp i0 a)
  intro u hu
  have := key Finset.univ u (fun i hi => absurd (Finset.mem_univ i) hi)
  rwa [if_pos hu] at this

lemma TC (hn : 3 ≤ n) :
    (∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N → u = 1) ∨
    ((∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N → u = 1 ∨ u = zc n) ∧
      (SemidirectProduct.inl (zc n) : G n) ∈ N) ∨
    (∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N ↔ pr u = 1) ∨
    (∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N) := by
  by_cases hnc : ∃ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N ∧ ∃ i j, u i ≠ u j
  · obtain ⟨u, hu, i, j, hij⟩ := hnc
    have hne : i ≠ j := fun h => hij (by rw [h])
    have hall := T_pairs_all N hne (T_pair N hu hij)
    have hE := E_sub N i hall
    by_cases hodd : ∃ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N ∧ pr u ≠ 1
    · right; right; right
      obtain ⟨v, hv, hpv⟩ := hodd
      intro w
      by_cases hw : pr w = 1
      · exact hE w hw
      · have hwv : pr (w * v) = 1 := by
          rw [pr_mul, M2_ne_one hw, M2_ne_one hpv, M2_sq]
        have := T_mul N (hE _ hwv) hv
        rwa [mul_assoc, sgn_sq, mul_one] at this
    · right; right; left
      intro u
      refine ⟨fun hu => ?_, hE u⟩
      by_contra hcon
      exact hodd ⟨u, hu, hcon⟩
  · have hconst : ∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N → ∀ i j, u i = u j := by
      intro u hu i j
      by_contra hcon
      exact hnc ⟨u, hu, i, j, hcon⟩
    have hform : ∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N → u = 1 ∨ u = zc n := by
      intro u hu
      by_cases h0 : u ⟨0, by omega⟩ = 1
      · left; funext i; rw [hconst u hu i ⟨0, by omega⟩, h0]; rfl
      · right; funext i; rw [hconst u hu i ⟨0, by omega⟩, M2_ne_one h0]; rfl
    by_cases hz : (SemidirectProduct.inl (zc n) : G n) ∈ N
    · right; left; exact ⟨hform, hz⟩
    · left
      intro u hu
      rcases hform u hu with h | h
      · exact h
      · exact absurd (h ▸ hu) hz

end normal

lemma exists_fresh {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have hlt : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    calc ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      _ < n := by omega
      _ = (Finset.univ : Finset (Fin n)).card := by simp
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, fun h => hc (by simp [h]), fun h => hc (by simp [h])⟩

lemma perm_central {n : ℕ} (hn : 3 ≤ n) (k : Equiv.Perm (Fin n))
    (h : ∀ g : Equiv.Perm (Fin n), g * k = k * g) : k = 1 := by
  by_contra hne
  obtain ⟨i, hki⟩ : ∃ i, k i ≠ i := by
    by_contra hcon
    push Not at hcon
    exact hne (Equiv.ext hcon)
  obtain ⟨j, hji, hjk⟩ := exists_fresh hn i (k i)
  have h1 := congrArg (fun f : Equiv.Perm (Fin n) => f j) (h (Equiv.swap i j))
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at h1
  have h2 : Equiv.swap i j (k j) = k i := h1
  have h3 : k j = Equiv.swap i j (k i) := by
    rw [← h2, Equiv.swap_apply_self]
  rw [Equiv.swap_apply_of_ne_of_ne hki (fun h' => hjk h'.symm)] at h3
  exact hji (k.injective h3)

lemma sign_comm {n : ℕ} (g k : Equiv.Perm (Fin n)) : Equiv.Perm.sign (g * k * g⁻¹ * k⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign k) with h' | h' <;> simp [h, h']

lemma K_cases {n : ℕ} (hn : 5 ≤ n) (K : Subgroup (Equiv.Perm (Fin n))) [K.Normal] :
    K = ⊥ ∨ alternatingGroup (Fin n) ≤ K := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  have hnorm : (K.comap (alternatingGroup (Fin n)).subtype).Normal := inferInstance
  rcases hsimple.eq_bot_or_eq_top_of_normal _ hnorm with h | h
  · left
    by_contra hK
    obtain ⟨⟨k, hk⟩, hk1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hK
    apply hk1
    have hkk : k = 1 := by
      apply perm_central (by omega)
      intro g
      have hc : g * k * g⁻¹ * k⁻¹ ∈ K :=
        K.mul_mem (Subgroup.Normal.conj_mem ‹_› k hk g) (K.inv_mem hk)
      have hA : g * k * g⁻¹ * k⁻¹ ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup]; exact sign_comm g k
      have hmem : (⟨_, hA⟩ : alternatingGroup (Fin n)) ∈ K.comap (alternatingGroup (Fin n)).subtype
        := hc
      rw [h] at hmem
      have := (Subgroup.mem_bot.1 hmem)
      have h1 : g * k * g⁻¹ * k⁻¹ = 1 := congrArg Subtype.val this
      calc g * k = (g * k * g⁻¹ * k⁻¹) * (k * g) := by group
        _ = k * g := by rw [h1, one_mul]
    exact Subtype.ext hkk
  · right
    intro a ha
    have hmem : (⟨a, ha⟩ : alternatingGroup (Fin n)) ∈ K.comap (alternatingGroup (Fin n)).subtype
      := by rw [h]; trivial
    exact hmem

lemma K_A_or_top {n : ℕ} (K : Subgroup (Equiv.Perm (Fin n))) (hA : alternatingGroup (Fin n) ≤ K) :
    K = alternatingGroup (Fin n) ∨ K = ⊤ := by
  by_cases hle : K ≤ alternatingGroup (Fin n)
  · left; exact le_antisymm hle hA
  · right
    rw [SetLike.not_le_iff_exists] at hle
    obtain ⟨k, hk, hkA⟩ := hle
    have hk' : Equiv.Perm.sign k = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign k) with h | h
      · exact absurd (Equiv.Perm.mem_alternatingGroup.2 h) hkA
      · exact h
    rw [eq_top_iff]
    intro g _
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
    · exact hA (Equiv.Perm.mem_alternatingGroup.2 h)
    · have : k⁻¹ * g ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hk', h]; decide
      have := hA this
      have := K.mul_mem hk this
      simpa using this

lemma comm_left {n : ℕ} (u : Sgn n) (x : G n) :
    (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹ * x⁻¹ : G n) =
      SemidirectProduct.inl (u * (permAct n x.right u)⁻¹) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp
    rw [mul_right_comm u, mul_inv_cancel_right]
  · simp

section normal2
variable {n : ℕ} (N : Subgroup (G n)) [N.Normal]

lemma right_one {x : G n} (h : x.right = 1) : x = SemidirectProduct.inl x.left := by
  refine SemidirectProduct.ext ?_ ?_ <;> simp [h]

omit [N.Normal] in
lemma fill {y x : G n} (hy : y ∈ N) (hr : x.right = y.right)
    (hu : (SemidirectProduct.inl (x.left * y.left⁻¹) : G n) ∈ N) : x ∈ N := by
  have : x = SemidirectProduct.inl (x.left * y.left⁻¹) * y := by
    refine SemidirectProduct.ext ?_ ?_
    · simp
    · simp [hr]
  rw [this]; exact N.mul_mem hu hy

omit [N.Normal] in
lemma fillE (hT : ∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N ↔ pr u = 1) {y x : G n}
    (hy : y ∈ N) (hr : x.right = y.right) (hp : pr x.left = pr y.left) : x ∈ N := by
  apply fill N hy hr
  rw [hT, pr_mul, pr_inv, hp, M2_sq]

omit [N.Normal] in
lemma U_eq (hT : ∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N ↔ pr u = 1) {x y : G n}
    (hx : x ∈ N) (hy : y ∈ N) (hr : x.right = y.right) : aHom n x = aHom n y := by
  have hz : x * y⁻¹ ∈ N := N.mul_mem hx (N.inv_mem hy)
  have hzr : (x * y⁻¹).right = 1 := by simp [hr]
  have h1 := (hT (x * y⁻¹).left).1 (by rw [← right_one hzr]; exact hz)
  have h2 : aHom n (x * y⁻¹) = 1 := h1
  rw [map_mul, map_inv, M2_inv] at h2
  exact M2_mul_eq_one h2

omit [N.Normal] in
lemma claimA (hT : ∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N ↔ pr u = 1)
    (hK : ∀ σ ∈ alternatingGroup (Fin n), ∃ y ∈ N, y.right = σ) :
    ∀ σ ∈ alternatingGroup (Fin n), ∀ x ∈ N, x.right = σ → aHom n x = 1 := by
  intro σ hσ
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating] at hσ
  have hcl : ∀ τ : Equiv.Perm (Fin n), τ ∈ Subgroup.closure {σ : Equiv.Perm (Fin n) | σ.IsThreeCycle}
      → τ ∈ alternatingGroup (Fin n) := by
    intro τ hτ
    rwa [Equiv.Perm.closure_three_cycles_eq_alternating] at hτ
  refine Subgroup.closure_induction
    (p := fun σ _ => ∀ x ∈ N, x.right = σ → aHom n x = 1) ?_ ?_ ?_ ?_ hσ
  · intro c hc x hx hxc
    have hc3 : c ^ 3 = 1 := by
      have := pow_orderOf_eq_one c
      rwa [Equiv.Perm.IsThreeCycle.orderOf hc] at this
    have h4 : (x ^ 4).right = x.right := by
      have : (x ^ 4).right = x.right ^ 4 :=
        map_pow (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)) x 4
      rw [this, hxc, show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hc3, one_mul]
    have := U_eq N hT hx (N.pow_mem hx 4) h4.symm
    rw [this, map_pow, M2_pow4]
  · intro x hx hx1
    exact (hT x.left).1 (by rw [← right_one hx1]; exact hx)
  · intro σ τ hσ' hτ' ihσ ihτ x hx hxr
    obtain ⟨y, hy, hyr⟩ := hK σ (hcl σ hσ')
    obtain ⟨z, hz, hzr⟩ := hK τ (hcl τ hτ')
    have := U_eq N hT hx (N.mul_mem hy hz) (by simp [hxr, hyr, hzr])
    rw [this, map_mul, ihσ y hy hyr, ihτ z hz hzr, one_mul]
  · intro σ hσ' ihσ x hx hxr
    obtain ⟨y, hy, hyr⟩ := hK σ (hcl σ hσ')
    have := U_eq N hT hx (N.inv_mem hy) (by simp [hxr, hyr])
    rw [this, map_inv, ihσ y hy hyr, inv_one]

end normal2

lemma toM_one : toM 1 = 1 := by simp [toM]

lemma toM_neg : toM (-1) = Multiplicative.ofAdd 1 := by
  have : (-1 : ℤˣ) ≠ 1 := by decide
  simp [toM, this]

lemma classify {n : ℕ} (hn : 5 ≤ n) (N : Subgroup (G n)) [N.Normal] : ∃ i : Fin 9, N = H n i := by
  have hn3 : 3 ≤ n := by omega
  have hTC := TC N hn3
  by_cases hK : ∀ x ∈ N, x.right = 1
  · have hx : ∀ x ∈ N, x = SemidirectProduct.inl x.left := fun x hx' => right_one (hK x hx')
    have hxT : ∀ x ∈ N, (SemidirectProduct.inl x.left : G n) ∈ N := fun x hx' => by
      have e := hx x hx'
      rw [e] at hx'
      exact hx'
    rcases hTC with h1 | ⟨h2, hz⟩ | h3 | h4
    · refine ⟨0, Subgroup.ext fun x => ?_⟩
      rw [mem_H0]
      constructor
      · intro hxN
        rw [hx x hxN, h1 _ (hxT x hxN), map_one]
      · rintro rfl; exact N.one_mem
    · refine ⟨1, Subgroup.ext fun x => ?_⟩
      rw [mem_H1]
      constructor
      · intro hxN
        rcases h2 _ (hxT x hxN) with h | h
        · left; rw [hx x hxN, h, map_one]
        · right; rw [hx x hxN, h]; rfl
      · rintro (rfl | rfl)
        · exact N.one_mem
        · exact hz
    · refine ⟨2, Subgroup.ext fun x => ?_⟩
      rw [mem_H2]
      constructor
      · intro hxN
        exact ⟨hK x hxN, (h3 _).1 (hxT x hxN)⟩
      · rintro ⟨hr, hp⟩
        rw [right_one hr]; exact (h3 _).2 hp
    · refine ⟨3, Subgroup.ext fun x => ?_⟩
      rw [mem_H3]
      exact ⟨hK x, fun hr => by rw [right_one hr]; exact h4 _⟩
  · push Not at hK
    obtain ⟨x0, hx0, hx0r⟩ := hK
    obtain ⟨i, hi⟩ : ∃ i, x0.right i ≠ i := by
      by_contra hcon
      push Not at hcon
      exact hx0r (Equiv.ext hcon)
    obtain ⟨k, hki, hkσ⟩ := exists_fresh hn3 i (x0.right i)
    have hcN : (SemidirectProduct.inl (e i) * x0 * (SemidirectProduct.inl (e i))⁻¹ * x0⁻¹ : G n)
        ∈ N := N.mul_mem (Subgroup.Normal.conj_mem ‹_› x0 hx0 _) (N.inv_mem hx0)
    rw [comm_left, act_e, e_inv] at hcN
    have hu0i : (e i * e (x0.right i)) i = Multiplicative.ofAdd 1 := by
      rw [Pi.mul_apply, e_same, e_ne hi.symm, mul_one]
    have hu0k : (e i * e (x0.right i)) k = 1 := by
      rw [Pi.mul_apply, e_ne hki, e_ne hkσ, mul_one]
    have hTC' : (∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N ↔ pr u = 1) ∨
        (∀ u : Sgn n, (SemidirectProduct.inl u : G n) ∈ N) := by
      rcases hTC with h1 | ⟨h2, _⟩ | h3 | h4
      · exfalso
        have := congrFun (h1 _ hcN) i
        rw [hu0i] at this
        exact M2_g_ne_one this
      · exfalso
        rcases h2 _ hcN with h | h
        · have := congrFun h i
          rw [hu0i] at this
          exact M2_g_ne_one this
        · have := congrFun h k
          rw [hu0k] at this
          exact M2_g_ne_one this.symm
      · exact Or.inl h3
      · exact Or.inr h4
    have hKn : (N.map (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n))).Normal :=
      Subgroup.Normal.map ‹_› _ SemidirectProduct.rightHom_surjective
    have hKnb : N.map (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)) ≠ ⊥ := by
      intro h
      have : x0.right ∈ N.map (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)) :=
        ⟨x0, hx0, rfl⟩
      rw [h] at this
      exact hx0r (Subgroup.mem_bot.1 this)
    have hAK := (K_cases hn _).resolve_left hKnb
    have hKA : ∀ σ ∈ alternatingGroup (Fin n), ∃ y ∈ N, y.right = σ := fun σ hσ => by
      obtain ⟨y, hy, hyr⟩ := Subgroup.mem_map.1 (hAK hσ)
      exact ⟨y, hy, hyr⟩
    rcases K_A_or_top _ hAK with hKe | hKe
    · have hsign : ∀ y ∈ N, Equiv.Perm.sign y.right = 1 := fun y hy => by
        have : y.right ∈ N.map (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)) :=
          ⟨y, hy, rfl⟩
        rw [hKe] at this
        exact Equiv.Perm.mem_alternatingGroup.1 this
      rcases hTC' with h3 | h4
      · refine ⟨4, Subgroup.ext fun x => ?_⟩
        rw [mem_H4]
        constructor
        · intro hxN
          exact ⟨claimA N h3 hKA _ (Equiv.Perm.mem_alternatingGroup.2 (hsign x hxN)) x hxN rfl,
            hsign x hxN⟩
        · rintro ⟨hp, hs⟩
          have hxA : x.right ∈ alternatingGroup (Fin n) := Equiv.Perm.mem_alternatingGroup.2 hs
          obtain ⟨y, hy, hyr⟩ := hKA _ hxA
          have hay := claimA N h3 hKA _ hxA y hy hyr
          exact fillE N h3 hy hyr.symm (by rw [hp]; exact hay.symm)
      · refine ⟨5, Subgroup.ext fun x => ?_⟩
        rw [mem_H5]
        constructor
        · exact hsign x
        · intro hs
          have hxA : x.right ∈ alternatingGroup (Fin n) := Equiv.Perm.mem_alternatingGroup.2 hs
          obtain ⟨y, hy, hyr⟩ := hKA _ hxA
          exact fill N hy hyr.symm (h4 _)
    · have hall : ∀ σ : Equiv.Perm (Fin n), ∃ y ∈ N, y.right = σ := fun σ => by
        have : σ ∈ N.map (SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)) := by
          rw [hKe]; trivial
        obtain ⟨y, hy, hyr⟩ := Subgroup.mem_map.1 this
        exact ⟨y, hy, hyr⟩
      rcases hTC' with h3 | h4
      · obtain ⟨j, hji, -⟩ := exists_fresh hn3 i i
        obtain ⟨yt, hyt, hytr⟩ := hall (Equiv.swap i j)
        have hB : ∀ x ∈ N, aHom n x = if Equiv.Perm.sign x.right = 1 then 1 else aHom n yt := by
          intro x hx
          by_cases hs : Equiv.Perm.sign x.right = 1
          · rw [if_pos hs]
            exact claimA N h3 hKA _ (Equiv.Perm.mem_alternatingGroup.2 hs) x hx rfl
          · rw [if_neg hs]
            have hs' : Equiv.Perm.sign x.right = -1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign x.right) with h | h
              · exact absurd h hs
              · exact h
            have hz : x * yt⁻¹ ∈ N := N.mul_mem hx (N.inv_mem hyt)
            have hzs : Equiv.Perm.sign (x * yt⁻¹).right = 1 := by
              rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hytr, map_mul, map_inv,
                hs', Equiv.Perm.sign_swap hji.symm]
              decide
            have := claimA N h3 hKA _ (Equiv.Perm.mem_alternatingGroup.2 hzs) _ hz rfl
            rw [map_mul, map_inv, M2_inv] at this
            exact M2_mul_eq_one this
        by_cases hc : aHom n yt = 1
        · refine ⟨6, Subgroup.ext fun x => ?_⟩
          rw [mem_H6]
          constructor
          · intro hxN
            have := hB x hxN
            rw [hc, ite_self] at this
            exact this
          · intro hp
            obtain ⟨y, hy, hyr⟩ := hall x.right
            have hay := hB y hy
            rw [hc, ite_self] at hay
            exact fillE N h3 hy hyr.symm (by rw [hp]; exact hay.symm)
        · have hc' : aHom n yt = Multiplicative.ofAdd 1 := M2_ne_one hc
          have hv : ∀ x ∈ N, aHom n x = toM (Equiv.Perm.sign x.right) := by
            intro x hx
            rw [hB x hx]
            by_cases hs : Equiv.Perm.sign x.right = 1
            · rw [if_pos hs, hs, toM_one]
            · have hs' : Equiv.Perm.sign x.right = -1 := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign x.right) with h | h
                · exact absurd h hs
                · exact h
              rw [if_neg hs, hs', toM_neg, hc']
          refine ⟨7, Subgroup.ext fun x => ?_⟩
          rw [mem_H7]
          constructor
          · intro hxN
            exact hv x hxN
          · intro hp
            obtain ⟨y, hy, hyr⟩ := hall x.right
            have hay := hv y hy
            rw [hyr] at hay
            exact fillE N h3 hy hyr.symm (by rw [hp]; exact hay.symm)
      · refine ⟨8, Subgroup.ext fun x => ⟨fun _ => mem_H8 x, fun _ => ?_⟩⟩
        obtain ⟨y, hy, hyr⟩ := hall x.right
        exact fill N hy hyr.symm (h4 _)

lemma zt_comm {n : ℕ} (g : G n) : g * zt n = zt n * g := by
  refine SemidirectProduct.ext ?_ ?_
  · funext i
    simp [zt, zc, act_apply, mul_comm]
  · simp [zt]

lemma hom_conj {n : ℕ} {A : Type*} [CommGroup A] (f : G n →* A) (g x : G n) :
    f (g * x * g⁻¹) = f x := by
  rw [map_mul, map_mul, map_inv, mul_comm (f g) (f x), mul_assoc, mul_inv_cancel, mul_one]

lemma H_normal {n : ℕ} (a : Fin 9) : (H n a).Normal := by
  fin_cases a
  · show (⊥ : Subgroup (G n)).Normal
    infer_instance
  · refine ⟨fun x hx g => ?_⟩
    have hx' := (mem_H1 x).1 hx
    show g * x * g⁻¹ ∈ H n 1
    rw [mem_H1]
    rcases hx' with rfl | rfl
    · left; simp
    · right; rw [zt_comm g, mul_inv_cancel_right]
  · show ((SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)).ker ⊓ (aHom n).ker).Normal
    infer_instance
  · show ((SemidirectProduct.rightHom : G n →* Equiv.Perm (Fin n)).ker).Normal
    infer_instance
  · show ((aHom n).ker ⊓ (sgHom n).ker).Normal
    infer_instance
  · show ((sgHom n).ker).Normal
    infer_instance
  · show ((aHom n).ker).Normal
    infer_instance
  · refine ⟨fun x hx g => ?_⟩
    have hx' : aHom n x = (toM.comp (sgHom n)) x := hx
    show aHom n (g * x * g⁻¹) = (toM.comp (sgHom n)) (g * x * g⁻¹)
    rw [hom_conj (aHom n), hom_conj (toM.comp (sgHom n))]
    exact hx'
  · show (⊤ : Subgroup (G n)).Normal
    infer_instance

section tests
variable {n : ℕ} (i j k : Fin n)

def tst : Fin 5 → G n
  | 0 => ⟨e i * e j, 1⟩
  | 1 => ⟨e i, 1⟩
  | 2 => ⟨1, Equiv.swap i j * Equiv.swap j k⟩
  | 3 => ⟨1, Equiv.swap i j⟩
  | 4 => ⟨e i, Equiv.swap i j⟩

def Rt : Fin 5 → Bool
  | 0 => true
  | 1 => true
  | _ => false

def Pt : Fin 5 → M2
  | 1 => Multiplicative.ofAdd 1
  | 4 => Multiplicative.ofAdd 1
  | _ => 1

def St : Fin 5 → ℤˣ
  | 3 => -1
  | 4 => -1
  | _ => 1

def tab : Fin 9 → Fin 5 → Bool :=
  ![![false, false, false, false, false], ![false, false, false, false, false],
    ![true, false, false, false, false], ![true, true, false, false, false],
    ![true, false, true, false, false], ![true, true, true, false, false],
    ![true, false, true, true, false], ![true, false, true, false, true],
    ![true, true, true, true, true]]

lemma tst_R (hij : i ≠ j) (hik : i ≠ k) (b : Fin 5) : (tst i j k b).right = 1 ↔ Rt b = true := by
  fin_cases b
  · simp [tst, Rt]
  · simp [tst, Rt]
  · have : Equiv.swap i j * Equiv.swap j k ≠ 1 := by
      intro h
      have := congrArg (fun f : Equiv.Perm (Fin n) => f k) h
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.Perm.one_apply] at this
      exact hik this
    simp [tst, Rt, this]
  · have : Equiv.swap i j ≠ 1 := by
      intro h
      have := congrArg (fun f : Equiv.Perm (Fin n) => f i) h
      simp at this
      exact hij this.symm
    simp [tst, Rt, this]
  · have : Equiv.swap i j ≠ 1 := by
      intro h
      have := congrArg (fun f : Equiv.Perm (Fin n) => f i) h
      simp at this
      exact hij this.symm
    simp [tst, Rt, this]

lemma tst_P (b : Fin 5) : pr (tst i j k b).left = Pt b := by
  fin_cases b
  · simp [tst, Pt, pr_mul, pr_e, M2_sq]
  · simp [tst, Pt, pr_e]
  · simp [tst, Pt, pr_one]
  · simp [tst, Pt, pr_one]
  · simp [tst, Pt, pr_e]

lemma tst_S (hij : i ≠ j) (hjk : j ≠ k) (b : Fin 5) : Equiv.Perm.sign (tst i j k b).right = St b := by
  fin_cases b
  · simp [tst, St]
  · simp [tst, St]
  · simp [tst, St, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hjk]
  · simp [tst, St, Equiv.Perm.sign_swap hij]
  · simp [tst, St, Equiv.Perm.sign_swap hij]

lemma tst_ne_one (hij : i ≠ j) (hik : i ≠ k) (b : Fin 5) : tst i j k b ≠ 1 := by
  intro h
  have hl := congrArg SemidirectProduct.left h
  have hr := congrArg SemidirectProduct.right h
  fin_cases b
  · have := congrFun hl i
    revert this
    simp [tst, e_same, e_ne hij]
  · have := congrFun hl i
    revert this
    simp [tst, e_same]
  · have h2 := (tst_R i j k hij hik _).1 hr
    simp [Rt] at h2
  · have h2 := (tst_R i j k hij hik _).1 hr
    simp [Rt] at h2
  · have h2 := (tst_R i j k hij hik _).1 hr
    simp [Rt] at h2

lemma tst_ne_zt (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : Fin 5) : tst i j k b ≠ zt n := by
  intro h
  have hl := congrArg SemidirectProduct.left h
  have hr := congrArg SemidirectProduct.right h
  fin_cases b
  · have := congrFun hl k
    revert this
    simp [tst, zt, zc, e_ne hik.symm, e_ne hjk.symm]
    decide
  · have := congrFun hl j
    revert this
    simp [tst, zt, zc, e_ne hij.symm]
    decide
  · have h2 := (tst_R i j k hij hik _).1 hr
    simp [Rt] at h2
  · have h2 := (tst_R i j k hij hik _).1 hr
    simp [Rt] at h2
  · have h2 := (tst_R i j k hij hik _).1 hr
    simp [Rt] at h2

lemma tst_mem (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a : Fin 9) (b : Fin 5) :
    tst i j k b ∈ H n a ↔ tab a b = true := by
  have hR := tst_R i j k hij hik b
  have hP := tst_P i j k b
  have hS := tst_S i j k hij hjk b
  have hN := tst_ne_one i j k hij hik b
  have hZ := tst_ne_zt i j k hij hjk hik b
  fin_cases a
  · show tst i j k b ∈ H n 0 ↔ tab 0 b = true
    rw [mem_H0, (by decide : ∀ b : Fin 5, tab 0 b = false) b]
    simp [hN]
  · show tst i j k b ∈ H n 1 ↔ tab 1 b = true
    rw [mem_H1, (by decide : ∀ b : Fin 5, tab 1 b = false) b]
    simp [hN, hZ]
  · show tst i j k b ∈ H n 2 ↔ tab 2 b = true
    rw [mem_H2, hR, hP]
    exact (by decide : ∀ b : Fin 5, (Rt b = true ∧ Pt b = 1) ↔ tab 2 b = true) b
  · show tst i j k b ∈ H n 3 ↔ tab 3 b = true
    rw [mem_H3, hR]
    exact (by decide : ∀ b : Fin 5, Rt b = true ↔ tab 3 b = true) b
  · show tst i j k b ∈ H n 4 ↔ tab 4 b = true
    rw [mem_H4, hP, hS]
    exact (by decide : ∀ b : Fin 5, (Pt b = 1 ∧ St b = 1) ↔ tab 4 b = true) b
  · show tst i j k b ∈ H n 5 ↔ tab 5 b = true
    rw [mem_H5, hS]
    exact (by decide : ∀ b : Fin 5, St b = 1 ↔ tab 5 b = true) b
  · show tst i j k b ∈ H n 6 ↔ tab 6 b = true
    rw [mem_H6, hP]
    exact (by decide : ∀ b : Fin 5, Pt b = 1 ↔ tab 6 b = true) b
  · show tst i j k b ∈ H n 7 ↔ tab 7 b = true
    rw [mem_H7, hP, hS]
    exact (by decide : ∀ b : Fin 5, Pt b = toM (St b) ↔ tab 7 b = true) b
  · show tst i j k b ∈ H n 8 ↔ tab 8 b = true
    simp only [mem_H8, true_iff]
    exact (by decide : ∀ b : Fin 5, tab 8 b = true) b

end tests

lemma H_inj {n : ℕ} (hn3 : 3 ≤ n) : Function.Injective (H n) := by
  intro a a' h
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hjk : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hik : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have key : ∀ b, tab a b = tab a' b := fun b => by
    have h1 := tst_mem ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hij hjk hik a b
    have h2 := tst_mem ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hij hjk hik a' b
    rw [h] at h1
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
  have hdec : ∀ a a' : Fin 9, (∀ b, tab a b = tab a' b) →
      a = a' ∨ (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 0) := by decide
  have hzt : zt n ∈ H n 1 := (mem_H1 _).2 (Or.inr rfl)
  have hzt1 : zt n ≠ 1 := by
    intro h1
    have := congrFun (congrArg SemidirectProduct.left h1) ⟨0, by omega⟩
    simp [zt, zc] at this
  rcases hdec a a' key with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'
  · exfalso
    rw [← h, mem_H0] at hzt
    exact hzt1 hzt
  · exfalso
    rw [h, mem_H0] at hzt
    exact hzt1 hzt

lemma count {n : ℕ} (hn : 5 ≤ n) : Nat.card {N : Subgroup (G n) // N.Normal} = 9 := by
  let f : Fin 9 → {N : Subgroup (G n) // N.Normal} := fun a => ⟨H n a, H_normal a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a a' h
      exact H_inj (by omega) (congrArg Subtype.val h)
    · rintro ⟨N, hN⟩
      obtain ⟨i, hi⟩ := classify hn N
      exact ⟨i, Subtype.ext hi.symm⟩
  rw [← Nat.card_eq_of_bijective f hf]
  simp

end B339

theorem OMA.solution : type_of% @OMA.S_mo_339345.main := fun _ hn => B339.count hn
