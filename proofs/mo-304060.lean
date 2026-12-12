import OMAStatements.S_mo_304060

open OMA.S_mo_304060

namespace OMA.P_mo_304060

lemma zero_from {K A B : Type} [Ring K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f : A →ₗ[K] B) (h : Subsingleton A) : f = 0 := by
  ext x
  rw [h.elim x 0]
  simp

lemma const_bijective : Function.Bijective (fun (x : Fin 1 → ℤ) (_ : Fin 1) => x 0) := by
  constructor
  · intro x y h
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact congrFun h 0
  · intro y
    refine ⟨y, ?_⟩
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]

lemma not_trivial : ¬ Subsingleton (Fin 1 → ℤ) := by
  intro h
  have he := congrFun (h.elim (fun _ => (0 : ℤ)) (fun _ => 1)) 0
  exact (by decide : (0 : ℤ) ≠ 1) he

end OMA.P_mo_304060

open OMA.P_mo_304060

theorem OMA.solution : type_of% @OMA.S_mo_304060.main := by
  refine ⟨?_, ?_⟩
  · intro K _ E _ _ d step H _ _ inc G quad page edge inc_inj G_one G_top G_mono graded rows n
    have surj (k m : ℕ) : Function.Surjective (edgeComp K E step k m) := by
      induction m with
      | zero => exact fun y => ⟨y, rfl⟩
      | succ m ih => exact (edge (m + 2) k (by omega)).1.comp ih
    have vanish {b : ℕ} (base : ∀ q : ℕ, 1 ≤ q → q ≤ b → Subsingleton (E 2 0 q))
        (m : ℕ) (p q : ℤ) (hq : 1 ≤ q) (hb : q ≤ b) : Subsingleton (E (m + 2) p q) := by
      induction m with
      | zero =>
        have hcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
        exact rows q hq (by rw [← hcast]; exact base q.toNat (by omega) (by omega)) p
      | succ m ih =>
        obtain ⟨e⟩ := page (m + 2) p q (by omega)
        letI := ih
        exact e.injective.subsingleton
    constructor
    · intro base
      have mono (k m : ℕ) (hm : m ≤ k) (hk : k ≤ n + 1) :
          Function.Injective (edgeComp K E step k m) := by
        induction m with
        | zero => exact fun _ _ h => h
        | succ m ih =>
          have hd : Subsingleton (E (m + 2) ((k : ℤ) - (m + 2)) ((↑(m + 2 : ℕ) : ℤ) - 1)) := by
            by_cases h : (k : ℤ) < (m + 2 : ℕ)
            · exact quad _ _ _ (Or.inl (by omega))
            · exact vanish base m _ _ (by omega) (by omega)
          have hs : Function.Injective (step (m + 2) k) := by
            apply LinearMap.ker_eq_bot.mp
            rw [(edge (m + 2) k (by omega)).2]
            exact LinearMap.range_eq_bot.mpr (zero_from _ hd)
          exact hs.comp (ih (by omega))
      refine ⟨?_, (inc_inj _).comp (mono _ _ le_rfl le_rfl)⟩
      intro k hk
      have stable (j : ℕ) (hj : j ≤ k) : G k (j + 1) = G k 1 := by
        induction j with
        | zero => rfl
        | succ j ih =>
          obtain ⟨e⟩ := graded k (j + 1) hj
          letI := vanish base k ((k : ℤ) - (j + 1 : ℕ)) (j + 1 : ℕ) (by omega) (by omega)
          have ht := Submodule.Quotient.subsingleton_iff.mp e.injective.subsingleton
          have hle : G k (j + 1 + 1) ≤ G k (j + 1) := by
            intro x hx
            have hm : (⟨x, hx⟩ : G k (j + 1 + 1)) ∈
                (G k (j + 1)).comap (G k (j + 1 + 1)).subtype := by rw [ht]; trivial
            exact hm
          exact (le_antisymm hle (G_mono k (j + 1) hj)).trans (ih (by omega))
      have hi : Function.Surjective (inc k) :=
        LinearMap.range_eq_top.mp ((G_one k).symm.trans ((stable k le_rfl).symm.trans (G_top k)))
      exact ⟨(inc_inj k).comp (mono k k le_rfl (by omega)), hi.comp (surj k k)⟩
    · rintro ⟨bij, inj⟩ q
      induction q using Nat.strongRecOn with
      | ind q ih =>
        intro qpos qle
        have top : G q 1 = ⊤ := by
          rw [G_one, LinearMap.range_eq_top]
          exact fun y => by
            obtain ⟨x, hx⟩ := (bij q qle).2 y
            exact ⟨edgeComp K E step q q x, hx⟩
        have fill (j : ℕ) (hj : j ≤ q) : G q (j + 1) = ⊤ := by
          induction j with
          | zero => exact top
          | succ j ihj =>
            exact top_unique ((ihj (by omega)).ge.trans (G_mono q (j + 1) hj))
        obtain ⟨e⟩ := graded q q le_rfl
        have hlast : Subsingleton (E (q + 2) 0 q) := by
          have hq : Subsingleton (G q (q + 1) ⧸ (G q q).comap (G q (q + 1)).subtype) := by
            apply Submodule.Quotient.subsingleton_iff.mpr
            have hfill := fill (q - 1) (by omega)
            rw [show q - 1 + 1 = q by omega] at hfill
            simp [hfill]
          letI := hq
          simpa using e.surjective.subsingleton
        have pull (m : ℕ) (hm : m ≤ q) :
            Subsingleton (E (m + 2) 0 q) → Subsingleton (E 2 0 q) := by
          induction m with
          | zero => exact id
          | succ m ihm =>
            intro hnext
            have hz : d (m + 2) 0 (q : ℤ) (0 + (m + 2 : ℕ))
                ((q : ℤ) - (m + 2 : ℕ) + 1) rfl rfl = 0 := by
              by_cases h : m + 1 < q
              · let t := q - (m + 1)
                have ht : (t : ℤ) = (q : ℤ) - (m + 2 : ℕ) + 1 := by dsimp [t]; omega
                have hb (a : ℕ) (ha : 1 ≤ a) (hat : a ≤ t) : Subsingleton (E 2 0 a) :=
                  ih a (by dsimp [t] at hat; omega) ha (by dsimp [t] at hat; omega)
                letI := vanish hb m (0 + (m + 2 : ℕ)) ((q : ℤ) - (m + 2 : ℕ) + 1)
                  (by dsimp [t] at ht; omega) (by omega)
                ext x
                exact Subsingleton.elim _ _
              · have heq : q = m + 1 := by omega
                subst q
                have hinj : Function.Injective ((inc (m + 2)).comp (edgeComp K E step (m + 2) (m + 2))) := by
                  by_cases hle : m + 2 ≤ n
                  · exact (bij _ hle).1
                  · have he : m + 2 = n + 1 := by omega
                    exact (congrArg (fun k => Function.Injective ((inc k).comp
                      (edgeComp K E step k k))) he).mpr inj
                have hc : Function.Injective (step (m + 2) (m + 2) ∘
                    edgeComp K E step (m + 2) m) := by
                  intro x y hxy
                  exact hinj (congrArg (fun z => inc (m + 2) (step (m + 1 + 2) (m + 2) z)) hxy)
                have hs := hc.of_comp_right (surj (m + 2) m)
                apply LinearMap.range_eq_bot.mp
                have hr := (edge (m + 2) (m + 2) (by omega)).2
                rw [LinearMap.ker_eq_bot.mpr hs] at hr
                have ha : (↑(m + 2 : ℕ) : ℤ) - 1 = ↑(m + 1 : ℕ) := by omega
                have hb : (↑(m + 1 : ℕ) : ℤ) - ↑(m + 2 : ℕ) + 1 = 0 := by omega
                let P (p q p' q' : ℤ) : Prop :=
                  ∀ (hp : p' = p + (m + 2 : ℕ)) (hq : q' = q - (m + 2 : ℕ) + 1),
                    LinearMap.range (d (m + 2) p q p' q' hp hq) = ⊥
                have hP : P (↑(m + 2 : ℕ) - ↑(m + 2 : ℕ)) (↑(m + 2 : ℕ) - 1)
                    (↑(m + 2 : ℕ)) 0 := fun _ _ => hr.symm
                rw [sub_self, ha] at hP
                have hP' : P 0 (↑(m + 1 : ℕ)) (0 + ↑(m + 2 : ℕ))
                    (↑(m + 1 : ℕ) - ↑(m + 2 : ℕ) + 1) := by
                  rw [zero_add, hb]
                  exact hP
                exact hP' rfl rfl
            obtain ⟨e⟩ := page (m + 2) 0 (q : ℤ) (by omega)
            have hi := zero_from (d (m + 2) (0 - (m + 2 : ℕ)) ((q : ℤ) + (m + 2 : ℕ) - 1)
              0 (q : ℤ) (by omega) (by omega)) (quad _ _ _ (Or.inl (by omega)))
            rw [LinearMap.range_eq_bot.mpr hi] at e
            letI := hnext
            letI := e.surjective.subsingleton
            have hbot : (⊥ : Submodule K (E (m + 2) 0 q)).comap
                (LinearMap.ker (d (m + 2) 0 q _ _ rfl rfl)).subtype = ⊥ := by simp
            have he := Submodule.quotEquivOfEqBot _ hbot
            letI := he.surjective.subsingleton
            apply ihm (by omega)
            exact ⟨fun x y => congrArg Subtype.val (Subsingleton.elim
              (⟨x, LinearMap.mem_ker.mpr (by rw [hz]; rfl)⟩ :
                LinearMap.ker (d (m + 2) 0 q _ _ rfl rfl))
              ⟨y, LinearMap.mem_ker.mpr (by rw [hz]; rfl)⟩)⟩
        exact pull q le_rfl hlast
  · refine ⟨const_bijective, ?_, ?_, ?_, not_trivial⟩
    · intro r p q
      by_cases h : r = 2 ∧ p = 0 ∧ q = 1 ∧ p + r = 2 ∧ q - r + 1 = 0
      · obtain ⟨rfl, rfl, rfl, _, _⟩ := h
        simp [hopfDiff]
      · simp only [hopfDiff, dif_neg h, LinearMap.comp_zero]
    · intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact const_bijective
      · change Function.Bijective (fun _ : Fin 0 → ℤ => (0 : Fin 0 → ℤ))
        exact Function.bijective_of_subsingleton _
    · intro h
      change Function.Injective (fun _ : Fin 1 → ℤ => (0 : Fin 0 → ℤ)) at h
      exact not_trivial ⟨fun x y => h rfl⟩
