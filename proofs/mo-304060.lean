import OMAStatements.S_mo_304060

open OMA.S_mo_304060

namespace OMA.P_mo_304060

private lemma subsingleton_of_equiv {K : Type} [Ring K]
    {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) (hB : Subsingleton B) : Subsingleton A :=
  ⟨fun x y => e.injective (@Subsingleton.elim _ hB (e x) (e y))⟩

private lemma subsingleton_page_succ {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    (h_page : ∀ r p q, 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[K]
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
    {r : ℕ} {p q : ℤ} (hr : 2 ≤ r) (hE : Subsingleton (E r p q)) :
    Subsingleton (E (r + 1) p q) := by
  rcases h_page r p q hr with ⟨e⟩
  apply subsingleton_of_equiv e
  refine ⟨fun a b => ?_⟩
  rcases Submodule.mkQ_surjective _ a with ⟨x, rfl⟩
  rcases Submodule.mkQ_surjective _ b with ⟨y, rfl⟩
  have hxy : x = y := Subtype.ext (@Subsingleton.elim _ hE x.1 y.1)
  rw [hxy]

private lemma subsingleton_page_add {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    (h_page : ∀ r p q, 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[K]
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
    {p q : ℤ} (hE2 : Subsingleton (E 2 p q)) :
    ∀ m : ℕ, Subsingleton (E (m + 2) p q)
  | 0 => hE2
  | m + 1 => subsingleton_page_succ E d h_page (by omega)
      (subsingleton_page_add E d h_page hE2 m)

private lemma subsingleton_page_ge2 {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    (h_page : ∀ r p q, 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[K]
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
    {r : ℕ} {p q : ℤ} (hr : 2 ≤ r) (hE2 : Subsingleton (E 2 p q)) :
    Subsingleton (E r p q) := by
  have hm : r = (r - 2) + 2 := by omega
  rw [hm]
  exact subsingleton_page_add E d h_page hE2 (r - 2)

private lemma subsingleton_page_prev {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    (h_page : ∀ r p q, 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[K]
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
    {r : ℕ} {p q : ℤ} (hr : 2 ≤ r)
    (h_in : Subsingleton (E r (p - r) (q + r - 1)))
    (h_out : d r p q (p + r) (q - r + 1) rfl rfl = 0)
    (h_next : Subsingleton (E (r + 1) p q)) :
    Subsingleton (E r p q) := by
  rcases h_page r p q hr with ⟨e⟩
  have hQ : Subsingleton ((LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
      (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype) :=
    subsingleton_of_equiv e.symm h_next
  have hx0 : ∀ x : E r p q, x = 0 := by
    intro x
    have hxker : x ∈ LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl) := by
      simp only [LinearMap.mem_ker, h_out, LinearMap.zero_apply]
    let x' : LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl) := ⟨x, hxker⟩
    have hmk0 : Submodule.Quotient.mk x' =
        (0 : (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype) :=
      @Subsingleton.elim _ hQ _ _
    rw [Submodule.Quotient.mk_eq_zero] at hmk0
    rcases hmk0 with ⟨z, hz⟩
    have hz0 : z = 0 := @Subsingleton.elim _ h_in z 0
    rw [hz0, map_zero] at hz
    exact hz.symm
  exact ⟨fun x y => by rw [hx0 x, hx0 y]⟩

private lemma edgeComp_surj {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (h_surj : ∀ r k, 2 ≤ r → Function.Surjective (edgeStep r k))
    (k : ℕ) : ∀ m : ℕ, Function.Surjective (edgeComp K E edgeStep k m)
  | 0 => Function.surjective_id
  | m + 1 => (h_surj (m + 2) k (by omega)).comp (edgeComp_surj E edgeStep h_surj k m)

private lemma edgeComp_inj_of_steps {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (k : ℕ) :
    ∀ M : ℕ, (∀ m < M, Function.Injective (edgeStep (m + 2) k)) →
      Function.Injective (edgeComp K E edgeStep k M)
  | 0, _ => Function.injective_id
  | M + 1, h =>
      (h M (by omega)).comp
        (edgeComp_inj_of_steps E edgeStep k M (fun m hm => h m (by omega)))

private lemma edgeStep_inj_of_edgeComp {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (h_surj : ∀ r k, 2 ≤ r → Function.Surjective (edgeStep r k))
    (k m : ℕ) :
    ∀ M : ℕ, m < M → Function.Injective (edgeComp K E edgeStep k M) →
      Function.Injective (edgeStep (m + 2) k)
  | 0, hm, _ => (Nat.not_lt_zero m hm).elim
  | M + 1, hm, hinj => by
      by_cases hEq : m = M
      · subst hEq
        intro y1 y2 hy
        rcases edgeComp_surj E edgeStep h_surj k m y1 with ⟨x1, rfl⟩
        rcases edgeComp_surj E edgeStep h_surj k m y2 with ⟨x2, rfl⟩
        have hx : x1 = x2 := hinj hy
        rw [hx]
      · have hlt : m < M := by omega
        have hinj' : Function.Injective (edgeComp K E edgeStep k M) :=
          Function.Injective.of_comp hinj
        exact edgeStep_inj_of_edgeComp E edgeStep h_surj k m M hlt hinj'

private lemma G_eq_of_subquot_subsingleton {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (G : ∀ k : ℕ, ℕ → Submodule K (H k))
    (h_Gmono : ∀ k j, j ≤ k → G k j ≤ G k (j + 1))
    (h_Gquot : ∀ k j, j ≤ k →
      Nonempty ((G k (j + 1) ⧸ (G k j).comap (G k (j + 1)).subtype) ≃ₗ[K]
        E (k + 2) ((k : ℤ) - j) j))
    (k : ℕ)
    (hsub : ∀ j : ℕ, 1 ≤ j → j ≤ k → Subsingleton (E (k + 2) ((k : ℤ) - j) j)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → G k j = G k 1
  | 0, hj1, _ => (by omega : False).elim
  | 1, _, _ => rfl
  | j + 2, _, hjk => by
      have hprev : G k (j + 1) = G k 1 :=
        G_eq_of_subquot_subsingleton E H G h_Gmono h_Gquot k hsub (j + 1) (by omega) (by omega)
      rcases h_Gquot k (j + 1) (by omega) with ⟨e⟩
      have hQ : Subsingleton (G k (j + 2) ⧸ (G k (j + 1)).comap (G k (j + 2)).subtype) :=
        subsingleton_of_equiv e (hsub (j + 1) (by omega) (by omega))
      have hle : G k (j + 2) ≤ G k (j + 1) := by
        intro x hx
        have hmk0 : Submodule.Quotient.mk (⟨x, hx⟩ : G k (j + 2)) =
            (0 : G k (j + 2) ⧸ (G k (j + 1)).comap (G k (j + 2)).subtype) :=
          @Subsingleton.elim _ hQ _ _
        rw [Submodule.Quotient.mk_eq_zero] at hmk0
        exact hmk0
      have hge : G k (j + 1) ≤ G k (j + 2) := h_Gmono k (j + 1) (by omega)
      rw [le_antisymm hle hge, hprev]

private lemma G_mono_le {K : Type} [Ring K]
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (G : ∀ k : ℕ, ℕ → Submodule K (H k))
    (h_Gmono : ∀ k j, j ≤ k → G k j ≤ G k (j + 1))
    (k : ℕ) : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → G k 1 ≤ G k j
  | 0, hj1, _ => (by omega : False).elim
  | 1, _, _ => le_refl _
  | j + 2, _, hjk =>
      le_trans (G_mono_le H G h_Gmono k (j + 1) (by omega) (by omega)) (h_Gmono k (j + 1) (by omega))

private lemma vietoris_begle_forward {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (edgeInc : ∀ k : ℕ, E (k + 2) k 0 →ₗ[K] H k)
    (G : ∀ k : ℕ, ℕ → Submodule K (H k))
    (h_fq : ∀ r p q, (p < 0 ∨ q < 0) → Subsingleton (E r p q))
    (h_page : ∀ r p q, 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[K]
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
    (h_edge : ∀ r k, 2 ≤ r → Function.Surjective (edgeStep r k) ∧
      LinearMap.ker (edgeStep r k) =
        LinearMap.range (d r ((k : ℤ) - r) (r - 1) k 0 (by omega) (by omega)))
    (h_inc : ∀ k, Function.Injective (edgeInc k))
    (h_G1 : ∀ k, G k 1 = LinearMap.range (edgeInc k))
    (h_Gtop : ∀ k, G k (k + 1) = ⊤)
    (h_Gmono : ∀ k j, j ≤ k → G k j ≤ G k (j + 1))
    (h_Gquot : ∀ k j, j ≤ k →
      Nonempty ((G k (j + 1) ⧸ (G k j).comap (G k (j + 1)).subtype) ≃ₗ[K]
        E (k + 2) ((k : ℤ) - j) j))
    (h_kunneth : ∀ q : ℤ, 1 ≤ q → Subsingleton (E 2 0 q) → ∀ p : ℤ, Subsingleton (E 2 p q))
    (n : ℕ)
    (h_acyc : ∀ q : ℕ, 1 ≤ q → q ≤ n → Subsingleton (E 2 0 q)) :
    (∀ k : ℕ, k ≤ n → Function.Bijective ((edgeInc k).comp (edgeComp K E edgeStep k k))) ∧
    Function.Injective ((edgeInc (n + 1)).comp (edgeComp K E edgeStep (n + 1) (n + 1))) := by
  have h_all_inj : ∀ k : ℕ, k ≤ n + 1 →
      Function.Injective ((edgeInc k).comp (edgeComp K E edgeStep k k)) := by
    intro k hk
    apply (h_inc k).comp
    apply edgeComp_inj_of_steps E edgeStep k k
    intro m hm
    rw [← LinearMap.ker_eq_bot, (h_edge (m + 2) k (by omega)).2, Submodule.eq_bot_iff]
    rintro _ ⟨z, rfl⟩
    have hdom : Subsingleton (E (m + 2) ((k : ℤ) - ↑(m + 2)) (↑(m + 2) - 1)) := by
      by_cases hmn : m + 1 ≤ n
      · have hq : (↑(m + 2) : ℤ) - 1 = ↑(m + 1) := by omega
        rw [hq]
        have hE2 : Subsingleton (E 2 ((k : ℤ) - ↑(m + 2)) ↑(m + 1)) :=
          h_kunneth ↑(m + 1) (by omega) (h_acyc (m + 1) (by omega) hmn) _
        exact subsingleton_page_ge2 E d h_page (by omega) hE2
      · exact h_fq (m + 2) _ _ (Or.inl (by omega))
    have hz0 : z = 0 := @Subsingleton.elim _ hdom z 0
    rw [hz0, map_zero]
  refine ⟨?_, h_all_inj (n + 1) (le_refl _)⟩
  intro k hk
  refine ⟨h_all_inj k (by omega), ?_⟩
  have h_inc_surj : Function.Surjective (edgeInc k) := by
    have hGeq : G k (k + 1) = G k 1 := by
      apply G_eq_of_subquot_subsingleton E H G h_Gmono h_Gquot k
      intro j hj1 hjk
      have hE2 : Subsingleton (E 2 ((k : ℤ) - j) j) :=
        h_kunneth j (by omega) (h_acyc j hj1 (by omega)) _
      exact subsingleton_page_ge2 E d h_page (by omega) hE2
      · omega
      · exact le_refl _
    have hrange : LinearMap.range (edgeInc k) = ⊤ := by
      rw [← h_G1 k, ← hGeq, h_Gtop k]
    intro y
    have hy : y ∈ LinearMap.range (edgeInc k) := by rw [hrange]; trivial
    exact hy
  exact h_inc_surj.comp (edgeComp_surj E edgeStep (fun r k hr => (h_edge r k hr).1) k k)

private lemma range_eq_bot_of_d_eq {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    {r : ℕ} {p1 q1 p1' q1' p2 q2 p2' q2' : ℤ}
    (hp : p1 = p2) (hq : q1 = q2) (hp' : p1' = p2') (hq' : q1' = q2')
    (h1a : p1' = p1 + r) (h1b : q1' = q1 - r + 1)
    (h2a : p2' = p2 + r) (h2b : q2' = q2 - r + 1)
    (hbot : LinearMap.range (d r p1 q1 p1' q1' h1a h1b) = ⊥) :
    LinearMap.range (d r p2 q2 p2' q2' h2a h2b) = ⊥ := by
  subst hp; subst hq; subst hp'; subst hq'
  exact hbot

private lemma vietoris_begle_converse_step {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (edgeInc : ∀ k : ℕ, E (k + 2) k 0 →ₗ[K] H k)
    (G : ∀ k : ℕ, ℕ → Submodule K (H k))
    (h_fq : ∀ r p q, (p < 0 ∨ q < 0) → Subsingleton (E r p q))
    (h_page : ∀ r p q, 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[K]
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
    (h_edge : ∀ r k, 2 ≤ r → Function.Surjective (edgeStep r k) ∧
      LinearMap.ker (edgeStep r k) =
        LinearMap.range (d r ((k : ℤ) - r) (r - 1) k 0 (by omega) (by omega)))
    (h_G1 : ∀ k, G k 1 = LinearMap.range (edgeInc k))
    (h_Gmono : ∀ k j, j ≤ k → G k j ≤ G k (j + 1))
    (h_Gquot : ∀ k j, j ≤ k →
      Nonempty ((G k (j + 1) ⧸ (G k j).comap (G k (j + 1)).subtype) ≃ₗ[K]
        E (k + 2) ((k : ℤ) - j) j))
    (h_kunneth : ∀ q : ℤ, 1 ≤ q → Subsingleton (E 2 0 q) → ∀ p : ℤ, Subsingleton (E 2 p q))
    (n : ℕ)
    (h_bij : ∀ k : ℕ, k ≤ n → Function.Bijective ((edgeInc k).comp (edgeComp K E edgeStep k k)))
    (h_inj : Function.Injective ((edgeInc (n + 1)).comp (edgeComp K E edgeStep (n + 1) (n + 1))))
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (ih : ∀ j : ℕ, j < q → 1 ≤ j → Subsingleton (E 2 0 j)) :
    Subsingleton (E 2 0 q) := by
  -- Step A: E_{q+2}^{0, q} is Subsingleton via surjectivity at k = q
  have h_inf : Subsingleton (E (q + 2) 0 q) := by
    have hsurj_inc : Function.Surjective (edgeInc q) :=
      Function.Surjective.of_comp (h_bij q hqn).2
    have hG1_top : G q 1 = ⊤ := by
      rw [h_G1 q, LinearMap.range_eq_top]
      exact hsurj_inc
    have hGq_top : G q q = ⊤ :=
      top_le_iff.mp (hG1_top ▸ G_mono_le H G h_Gmono q q hq1 (by omega))
    rcases h_Gquot q q (le_refl q) with ⟨e⟩
    have hQ : Subsingleton (G q (q + 1) ⧸ (G q q).comap (G q (q + 1)).subtype) := by
      refine ⟨fun a b => ?_⟩
      rcases Submodule.mkQ_surjective _ a with ⟨x, rfl⟩
      rcases Submodule.mkQ_surjective _ b with ⟨y, rfl⟩
      have hx0 : Submodule.Quotient.mk x =
          (0 : G q (q + 1) ⧸ (G q q).comap (G q (q + 1)).subtype) := by
        rw [Submodule.Quotient.mk_eq_zero]
        change x.1 ∈ G q q
        rw [hGq_top]
        trivial
      have hy0 : Submodule.Quotient.mk y =
          (0 : G q (q + 1) ⧸ (G q q).comap (G q (q + 1)).subtype) := by
        rw [Submodule.Quotient.mk_eq_zero]
        change y.1 ∈ G q q
        rw [hGq_top]
        trivial
      simp only [Submodule.mkQ_apply, hx0, hy0]
    have hEsub : Subsingleton (E (q + 2) ((q : ℤ) - q) q) := subsingleton_of_equiv e.symm hQ
    have h0 : ((q : ℤ) - q) = 0 := sub_self (q : ℤ)
    simpa only [h0] using hEsub
  -- Step B: transgression d_{q+1}^{0,q} = 0 from injectivity at k = q + 1
  have h_inj_qp1 : Function.Injective (edgeComp K E edgeStep (q + 1) (q + 1)) := by
    by_cases hlt : q + 1 ≤ n
    · exact Function.Injective.of_comp (h_bij (q + 1) hlt).1
    · have hEq : q + 1 = n + 1 := by omega
      rw [hEq]
      exact Function.Injective.of_comp h_inj
  have h_step_inj : Function.Injective (edgeStep (q + 1) (q + 1)) := by
    have h1 := edgeStep_inj_of_edgeComp E edgeStep (fun r k hr => (h_edge r k hr).1)
      (q + 1) (q - 1) (q + 1) (by omega) h_inj_qp1
    have hqm : (q - 1) + 2 = q + 1 := by omega
    exact hqm ▸ h1
  have h_trans_zero :
      d (q + 1) 0 q (0 + ↑(q + 1)) ((q : ℤ) - ↑(q + 1) + 1) rfl rfl = 0 := by
    have hker : LinearMap.ker (edgeStep (q + 1) (q + 1)) = ⊥ :=
      LinearMap.ker_eq_bot.mpr h_step_inj
    rw [(h_edge (q + 1) (q + 1) (by omega)).2] at hker
    have hrange0' :
        LinearMap.range (d (q + 1) 0 q (0 + ↑(q + 1)) ((q : ℤ) - ↑(q + 1) + 1) rfl rfl) = ⊥ :=
      range_eq_bot_of_d_eq E d (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) rfl rfl hker
    exact LinearMap.range_eq_bot.mp hrange0'
  have h_qp1 : Subsingleton (E (q + 1) 0 q) :=
    subsingleton_page_prev E d h_page (by omega)
      (h_fq (q + 1) _ _ (Or.inl (by omega))) h_trans_zero h_inf
  -- Step C: descend from r = q + 1 down to r = 2
  have h_desc : ∀ t : ℕ, t ≤ q - 1 → Subsingleton (E (q + 1 - t) 0 q) := by
    intro t
    induction t with
    | zero =>
        intro _
        simpa using h_qp1
    | succ t iht =>
        intro ht
        have hprev : Subsingleton (E (q + 1 - t) 0 q) := iht (by omega)
        have hstep_eq : q + 1 - t = (q + 1 - (t + 1)) + 1 := by omega
        rw [hstep_eq] at hprev
        set r := q + 1 - (t + 1) with hr_def
        have hr2 : 2 ≤ r := by omega
        have hrq : r ≤ q := by omega
        have h_targ_sub : Subsingleton (E r (0 + ↑r) ((q : ℤ) - ↑r + 1)) := by
          have hj_eq : (q : ℤ) - ↑r + 1 = ↑(q - r + 1) := by omega
          rw [hj_eq]
          have hE2j : Subsingleton (E 2 0 ↑(q - r + 1)) := ih (q - r + 1) (by omega) (by omega)
          have hE2p : Subsingleton (E 2 (0 + ↑r) ↑(q - r + 1)) :=
            h_kunneth ↑(q - r + 1) (by omega) hE2j _
          exact subsingleton_page_ge2 E d h_page hr2 hE2p
        have h_out_zero : d r 0 q (0 + ↑r) ((q : ℤ) - ↑r + 1) rfl rfl = 0 := by
          ext x
          exact @Subsingleton.elim _ h_targ_sub _ _
        exact subsingleton_page_prev E d h_page hr2
          (h_fq r _ _ (Or.inl (by omega))) h_out_zero hprev
  have h_end := h_desc (q - 1) (le_refl _)
  have h2 : q + 1 - (q - 1) = 2 := by omega
  rw [h2] at h_end
  exact h_end

private lemma vietoris_begle_converse {K : Type} [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
    (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
    (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
    (edgeInc : ∀ k : ℕ, E (k + 2) k 0 →ₗ[K] H k)
    (G : ∀ k : ℕ, ℕ → Submodule K (H k))
    (h_fq : ∀ r p q, (p < 0 ∨ q < 0) → Subsingleton (E r p q))
    (h_page : ∀ r p q, 2 ≤ r →
      Nonempty (E (r + 1) p q ≃ₗ[K]
        (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
          (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype))
    (h_edge : ∀ r k, 2 ≤ r → Function.Surjective (edgeStep r k) ∧
      LinearMap.ker (edgeStep r k) =
        LinearMap.range (d r ((k : ℤ) - r) (r - 1) k 0 (by omega) (by omega)))
    (h_G1 : ∀ k, G k 1 = LinearMap.range (edgeInc k))
    (h_Gmono : ∀ k j, j ≤ k → G k j ≤ G k (j + 1))
    (h_Gquot : ∀ k j, j ≤ k →
      Nonempty ((G k (j + 1) ⧸ (G k j).comap (G k (j + 1)).subtype) ≃ₗ[K]
        E (k + 2) ((k : ℤ) - j) j))
    (h_kunneth : ∀ q : ℤ, 1 ≤ q → Subsingleton (E 2 0 q) → ∀ p : ℤ, Subsingleton (E 2 p q))
    (n : ℕ)
    (h_bij : ∀ k : ℕ, k ≤ n → Function.Bijective ((edgeInc k).comp (edgeComp K E edgeStep k k)))
    (h_inj : Function.Injective ((edgeInc (n + 1)).comp (edgeComp K E edgeStep (n + 1) (n + 1)))) :
    ∀ q : ℕ, 1 ≤ q → q ≤ n → Subsingleton (E 2 0 q) := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
      intro hq1 hqn
      exact vietoris_begle_converse_step E d edgeStep H edgeInc G h_fq h_page h_edge
        h_G1 h_Gmono h_Gquot h_kunneth n h_bij h_inj q hq1 hqn
        (fun j hjlt hj1 => ih j hjlt hj1 (by omega))

private lemma hopf_sharpness :
    Function.Bijective (hopfDiff 2 0 1 2 0) ∧
    (∀ r p q, (hopfDiff r (p + r) (q - r + 1) (p + r + r) (q - r + 1 - r + 1)).comp
       (hopfDiff r p q (p + r) (q - r + 1)) = 0) ∧
    (∀ k : ℕ, k ≤ 1 → Function.Bijective (hopfEdge k)) ∧
    ¬ Function.Injective (hopfEdge 2) ∧
    ¬ Subsingleton (Fin (hopfDim 2 0 1) → ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro u v huv
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; simp [hopfDim] at this; omega)
      subst hi
      have h0 := congrFun huv ⟨0, by decide⟩
      simpa [hopfDiff] using h0
    · intro w
      refine ⟨fun _ => w ⟨0, by decide⟩, ?_⟩
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; simp [hopfDim] at this; omega)
      subst hi
      simp [hopfDiff]
  · intro r p q
    ext v i
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
    by_cases h1 : r = 2 ∧ p = 0 ∧ q = 1 ∧ p + r = 2 ∧ q - r + 1 = 0
    · rcases h1 with ⟨rfl, rfl, rfl, _, _⟩
      simp [hopfDiff]
    · simp [hopfDiff, h1]
  · intro k hk
    match k, hk with
    | 0, _ =>
        constructor
        · intro u v huv
          funext i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; simp [hopfDim] at this; omega)
          subst hi
          have h0 := congrFun huv ⟨0, by decide⟩
          simpa [hopfEdge] using h0
        · intro w
          refine ⟨fun _ => w ⟨0, by decide⟩, ?_⟩
          funext i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; simp [hopfTotalDim] at this; omega)
          subst hi
          simp [hopfEdge]
    | 1, _ =>
        constructor
        · intro u v _
          funext i
          exact Fin.elim0 i
        · intro w
          refine ⟨fun i => Fin.elim0 i, ?_⟩
          funext i
          exact Fin.elim0 i
  · intro hinj
    have h0 : hopfEdge 2 (fun _ => (1 : ℤ)) = hopfEdge 2 (fun _ => (0 : ℤ)) := by
      simp [hopfEdge]
    have h1 := congrFun (hinj h0) ⟨0, by decide⟩
    exact one_ne_zero h1
  · intro hsub
    have h0 : (fun _ : Fin (hopfDim 2 0 1) => (1 : ℤ)) = (fun _ => (0 : ℤ)) :=
      @Subsingleton.elim _ hsub _ _
    have h1 := congrFun h0 ⟨0, by decide⟩
    exact one_ne_zero h1

private theorem main_proof : type_of% @OMA.S_mo_304060.main := by
  refine ⟨?_, hopf_sharpness⟩
  intro K _ E _ _ d edgeStep H _ _ edgeInc G h_fq h_page h_edge h_inc h_G1 h_Gtop
    h_Gmono h_Gquot h_kunneth n
  constructor
  · exact vietoris_begle_forward E d edgeStep H edgeInc G h_fq h_page h_edge h_inc
      h_G1 h_Gtop h_Gmono h_Gquot h_kunneth n
  · rintro ⟨h_bij, h_inj⟩
    exact vietoris_begle_converse E d edgeStep H edgeInc G h_fq h_page h_edge
      h_G1 h_Gmono h_Gquot h_kunneth n h_bij h_inj

end OMA.P_mo_304060

theorem OMA.solution : type_of% @OMA.S_mo_304060.main := OMA.P_mo_304060.main_proof
