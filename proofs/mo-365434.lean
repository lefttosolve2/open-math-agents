import OMAStatements.S_mo_365434
open OMA.S_mo_365434
namespace OMAAux_S_mo_365434

theorem main_aux :
    ∀ (L : Type) [DistribLattice L] (g : Fin 3 → L), IsFree L g →
      ∀ α : L ≃o L, (∀ i, α (g i) = g (Equiv.swap (1 : Fin 3) 2 i)) →
        ¬ ∃ (X : Type) (h : X → ↥(fixedSublattice α)), IsFree (↥(fixedSublattice α)) h  := by
  intro L _ g hg α hα ⟨X, h, hF⟩
  have hχ : ∀ v : Fin 3 → Bool, ∃ χ : LatticeHom L Bool, ∀ i, χ (g i) = v i := fun v => (hg Bool v).exists
  choose χ hχ using hχ
  have huniq : ∀ χ' : LatticeHom L Bool, χ' = χ (fun i => χ' (g i)) := fun χ' =>
    (hg Bool (fun i => χ' (g i))).unique (fun _ => rfl) (hχ _)
  have hconst : ∀ (c : Bool) (a : L), χ (fun _ => c) a = c := by
    intro c a
    obtain ⟨k, hk⟩ : ∃ k : LatticeHom L Bool, ∀ x, k x = c :=
      ⟨{ toFun := fun _ => c, map_sup' := fun _ _ => (sup_idem c).symm,
         map_inf' := fun _ _ => (inf_idem c).symm }, fun _ => rfl⟩
    have : k = χ (fun _ => c) := (hg Bool (fun _ => c)).unique (fun _ => hk _) (hχ _)
    rw [← this, hk]
  have hsep : ∀ a b : L, ¬ a ≤ b → ∃ v, χ v a = true ∧ χ v b = false := by
    intro a b hab
    have hd : Disjoint (↑(Order.PFilter.principal a) : Set L) (↑(Order.Ideal.principal b) : Set L) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact hab (le_trans (Order.PFilter.mem_principal.mp hx) (Order.Ideal.mem_principal.mp hx'))
    obtain ⟨J, hJp, hbJ, hdJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
    classical
    have hinf : ∀ x y : L, x ⊓ y ∈ J ↔ x ∈ J ∨ y ∈ J := by
      intro x y
      constructor
      · exact fun hxy => hJp.mem_or_mem hxy
      · rintro (hx | hy)
        · exact J.lower inf_le_left hx
        · exact J.lower inf_le_right hy
    obtain ⟨k, hk⟩ : ∃ k : LatticeHom L Bool, ∀ x, k x = decide (x ∉ J) :=
      ⟨{ toFun := fun x => decide (x ∉ J),
         map_sup' := fun x y => by
           by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;> simp [Order.Ideal.sup_mem_iff, hx, hy]
         map_inf' := fun x y => by
           by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;> simp [hinf, hx, hy] }, fun _ => rfl⟩
    have haJ : a ∉ J := fun haJ =>
      Set.disjoint_left.mp hdJ (Order.PFilter.mem_principal.mpr le_rfl) haJ
    have hbJ' : b ∈ J := hbJ (Order.Ideal.mem_principal.mpr le_rfl)
    have e := huniq k
    refine ⟨fun i => k (g i), ?_, ?_⟩
    · rw [← e, hk]; simpa using haJ
    · rw [← e, hk]; simpa using hbJ'
  have hinv : ∀ (v : Fin 3 → Bool) (a : L), α a = a → χ v a = χ (v ∘ Equiv.swap (1 : Fin 3) 2) a := by
    intro v a ha
    obtain ⟨k, hk⟩ : ∃ k : LatticeHom L Bool, ∀ x, k x = χ v (α x) :=
      ⟨{ toFun := fun x => χ v (α x),
         map_sup' := fun x y => by rw [map_sup α, map_sup (χ v)]
         map_inf' := fun x y => by rw [map_inf α, map_inf (χ v)] }, fun _ => rfl⟩
    have : k = χ (v ∘ Equiv.swap (1 : Fin 3) 2) :=
      (hg Bool (v ∘ Equiv.swap (1 : Fin 3) 2)).unique (fun i => by rw [hk, hα, hχ]; rfl) (hχ _)
    rw [← this, hk, ha]
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → Fin 3 → Bool,
      r = ![![false,true,false], ![false,true,true], ![true,false,false], ![true,true,false]] := ⟨_, rfl⟩
  have hcases : ∀ v : Fin 3 → Bool, v = (fun _ => false) ∨ v = (fun _ => true) ∨
      ∃ j, r j = v ∨ r j = v ∘ Equiv.swap (1 : Fin 3) 2 := by
    rw [hr]; decide
  have hred : ∀ v : Fin 3 → Bool, (∃ b : fixedSublattice α, χ v b.1 = true) →
      (∃ c : fixedSublattice α, χ v c.1 = false) → ∃ j, ∀ a : fixedSublattice α, χ v a.1 = χ (r j) a.1 := by
    rintro v ⟨b, hb⟩ ⟨c, hc⟩
    rcases hcases v with hv | hv | ⟨j, hj | hj⟩
    · rw [hv, hconst] at hb; exact absurd hb Bool.false_ne_true
    · rw [hv, hconst] at hc; exact absurd hc.symm Bool.false_ne_true
    · exact ⟨j, fun a => by rw [hj]⟩
    · exact ⟨j, fun a => by rw [hj]; exact hinv v a.1 a.2⟩
  have hfix : ∀ i, α (g i) = g (Equiv.swap (1 : Fin 3) 2 i) := hα
  have f0 : α (g 0) = g 0 := by rw [hfix, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
  have f1 : α (g 1) = g 2 := by rw [hfix, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]
  have f2 : α (g 2) = g 1 := by rw [hfix, show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]
  obtain ⟨x0, hx0⟩ : ∃ x : fixedSublattice α, x.1 = g 0 := ⟨⟨g 0, f0⟩, rfl⟩
  obtain ⟨s, hs⟩ : ∃ x : fixedSublattice α, x.1 = g 1 ⊔ g 2 :=
    ⟨⟨g 1 ⊔ g 2, show α (g 1 ⊔ g 2) = g 1 ⊔ g 2 by rw [map_sup, f1, f2, sup_comm]⟩, rfl⟩
  obtain ⟨m, hm⟩ : ∃ x : fixedSublattice α, x.1 = g 1 ⊓ g 2 :=
    ⟨⟨g 1 ⊓ g 2, show α (g 1 ⊓ g 2) = g 1 ⊓ g 2 by rw [map_inf, f1, f2, inf_comm]⟩, rfl⟩
  have v0 : ∀ j, χ (r j) x0.1 = ![false,false,true,true] j := by
    intro j; rw [hx0, hχ, hr]; revert j; decide
  have vs : ∀ j, χ (r j) s.1 = ![true,true,false,true] j := by
    intro j; rw [hs, map_sup, hχ, hχ, hr]; revert j; decide
  have vm : ∀ j, χ (r j) m.1 = ![false,true,false,false] j := by
    intro j; rw [hm, map_inf, hχ, hχ, hr]; revert j; decide
  have hsepr : ∀ j k : Fin 4, (∀ a : fixedSublattice α, χ (r j) a.1 = χ (r k) a.1) → j = k := by
    intro j k hjk
    have a := hjk x0
    have b := hjk s
    have c := hjk m
    rw [v0, v0] at a
    rw [vs, vs] at b
    rw [vm, vm] at c
    clear hjk
    revert a b c
    revert j k
    decide
  have hboth : ∀ j : Fin 4, (∃ a : fixedSublattice α, χ (r j) a.1 = true) ∧
      (∃ a : fixedSublattice α, χ (r j) a.1 = false) := by
    intro j
    have key : ∀ j : Fin 4, (![false,false,true,true] j = true ∨ ![true,true,false,true] j = true) ∧
        (![false,false,true,true] j = false ∨ ![true,true,false,true] j = false ∨ ![false,true,false,false] j = false) := by decide
    obtain ⟨h1, h2⟩ := key j
    constructor
    · rcases h1 with h1 | h1
      · exact ⟨x0, by rw [v0]; exact h1⟩
      · exact ⟨s, by rw [vs]; exact h1⟩
    · rcases h2 with h2 | h2 | h2
      · exact ⟨x0, by rw [v0]; exact h2⟩
      · exact ⟨s, by rw [vs]; exact h2⟩
      · exact ⟨m, by rw [vm]; exact h2⟩
  have hθ : ∀ w : X → Bool, ∃ θ : LatticeHom (fixedSublattice α) Bool, ∀ x, θ (h x) = w x :=
    fun w => (hF Bool w).exists
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 4 → LatticeHom (fixedSublattice α) Bool, ∀ j a, ρ j a = χ (r j) a.1 :=
    ⟨fun j => { toFun := fun a => χ (r j) a.1,
                map_sup' := fun a b => map_sup (χ (r j)) a.1 b.1,
                map_inf' := fun a b => map_inf (χ (r j)) a.1 b.1 }, fun _ _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 4 → X → Bool, ∀ j x, Φ j x = χ (r j) (h x).1 := ⟨_, fun _ _ => rfl⟩
  have hΦinj : Function.Injective Φ := by
    intro j k hjk
    have e : ρ j = ρ k := (hF Bool (Φ j)).unique (fun x => by rw [hρ, hΦ]) (fun x => by rw [hρ, hjk, hΦ])
    exact hsepr j k (fun a => by rw [← hρ, ← hρ, e])
  have hΦnc : ∀ j, (∃ x, Φ j x = true) ∧ (∃ x, Φ j x = false) := by
    intro j
    have key : ∀ c : Bool, ¬ ∀ x, Φ j x = c := by
      intro c hc
      obtain ⟨k, hk⟩ : ∃ k : LatticeHom (fixedSublattice α) Bool, ∀ a, k a = c :=
        ⟨{ toFun := fun _ => c, map_sup' := fun _ _ => (sup_idem c).symm,
           map_inf' := fun _ _ => (inf_idem c).symm }, fun _ => rfl⟩
      have e : ρ j = k := (hF Bool (Φ j)).unique (fun x => by rw [hρ, hΦ]) (fun x => by rw [hk, hc])
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hboth j
      rw [← hρ, e, hk] at ha hb
      exact Bool.false_ne_true (hb.symm.trans ha)
    constructor
    · by_contra hc
      exact key false (fun x => by simpa using fun h => hc ⟨x, h⟩)
    · by_contra hc
      exact key true (fun x => by simpa using fun h => hc ⟨x, h⟩)
  have hFfin : Finite (fixedSublattice α) := by
    have hle : ∀ a b : fixedSublattice α, (∀ j, χ (r j) a.1 = χ (r j) b.1) → a.1 ≤ b.1 := by
      intro a b hab
      by_contra hc
      obtain ⟨v, h1, h2⟩ := hsep _ _ hc
      obtain ⟨j, hj⟩ := hred v ⟨a, h1⟩ ⟨b, h2⟩
      rw [hj, hab] at h1
      rw [hj, h1] at h2
      exact Bool.false_ne_true h2.symm
    refine Finite.of_injective (fun a : fixedSublattice α => fun j => χ (r j) a.1) (fun a b hab => ?_)
    exact Subtype.ext (le_antisymm (hle a b (congrFun hab)) (hle b a (fun j => (congrFun hab j).symm)))
  have hΦsurj : ∀ w : X → Bool, (∃ x, w x = true) → (∃ x, w x = false) → ∃ j, Φ j = w := by
    rintro w ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨θ, hθw⟩ := hθ w
    classical
    have := Fintype.ofFinite (fixedSublattice α)
    have hT : (Finset.univ.filter (fun a => θ a = true)).Nonempty := ⟨h p, by simp [hθw, hp]⟩
    have hFl : (Finset.univ.filter (fun a => θ a = false)).Nonempty := ⟨h q, by simp [hθw, hq]⟩
    obtain ⟨A, hA⟩ : ∃ A, A = (Finset.univ.filter (fun a => θ a = true)).inf' hT id := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = (Finset.univ.filter (fun a => θ a = false)).sup' hFl id := ⟨_, rfl⟩
    have hθA : θ A = true := by
      rw [hA, map_finset_inf']
      refine le_antisymm le_top (Finset.le_inf' _ _ (fun a ha => ?_))
      rw [Function.comp_apply, id_eq, (Finset.mem_filter.mp ha).2]
    have hθB : θ B = false := by
      rw [hB, map_finset_sup']
      refine le_antisymm (Finset.sup'_le _ _ (fun a ha => ?_)) bot_le
      rw [Function.comp_apply, id_eq, (Finset.mem_filter.mp ha).2]
    have hAB : ¬ A.1 ≤ B.1 := by
      intro hle
      have : θ A ≤ θ B := OrderHomClass.mono θ (show A ≤ B from hle)
      rw [hθA, hθB] at this
      exact absurd this (by decide)
    obtain ⟨v, h1, h2⟩ := hsep _ _ hAB
    have hv : ∀ a : fixedSublattice α, χ v a.1 = θ a := by
      intro a
      cases ha : θ a with
      | true =>
        have hle : A ≤ a := by
          rw [hA]
          exact Finset.inf'_le (b := a) id (by simp [ha])
        have : χ v A.1 ≤ χ v a.1 := OrderHomClass.mono (χ v) hle
        rw [h1] at this
        exact le_antisymm le_top this
      | false =>
        have hle : a ≤ B := by
          rw [hB]
          exact Finset.le_sup' (b := a) id (by simp [ha])
        have : χ v a.1 ≤ χ v B.1 := OrderHomClass.mono (χ v) hle
        rw [h2] at this
        exact le_antisymm this bot_le
    obtain ⟨j, hj⟩ := hred v ⟨A, h1⟩ ⟨B, h2⟩
    exact ⟨j, funext fun x => by rw [hΦ, ← hj, hv, hθw]⟩
  by_cases h3 : ∃ p q t : X, p ≠ q ∧ p ≠ t ∧ q ≠ t
  · obtain ⟨p, q, t, hpq, hpt, hqt⟩ := h3
    classical
    have hw : ∀ u : {u : Fin 3 → Bool // (∃ i, u i = true) ∧ (∃ i, u i = false)},
        ∃ j, Φ j p = u.1 0 ∧ Φ j q = u.1 1 ∧ Φ j t = u.1 2 := by
      rintro ⟨u, h1, h2⟩
      obtain ⟨w, hw⟩ : ∃ w : X → Bool, w = fun x => if x = p then u 0 else if x = q then u 1 else u 2 := ⟨_, rfl⟩
      have wp : w p = u 0 := by rw [hw]; simp
      have wq : w q = u 1 := by rw [hw]; simp [Ne.symm hpq]
      have wt : w t = u 2 := by rw [hw]; simp [Ne.symm hpt, Ne.symm hqt]
      have hex : ∀ i, ∃ x, w x = u i := by
        intro i
        fin_cases i
        · exact ⟨p, wp⟩
        · exact ⟨q, wq⟩
        · exact ⟨t, wt⟩
      obtain ⟨i, hi⟩ := h1
      obtain ⟨i', hi'⟩ := h2
      obtain ⟨x, hx⟩ := hex i
      obtain ⟨y, hy⟩ := hex i'
      obtain ⟨j, hj⟩ := hΦsurj w ⟨x, hx.trans hi⟩ ⟨y, hy.trans hi'⟩
      exact ⟨j, by rw [hj]; exact ⟨wp, wq, wt⟩⟩
    choose J hJ using hw
    have hJinj : Function.Injective J := by
      intro u u' huu
      apply Subtype.ext
      funext i
      have a := hJ u
      have b := hJ u'
      rw [huu] at a
      fin_cases i
      · exact a.1.symm.trans b.1
      · exact a.2.1.symm.trans b.2.1
      · exact a.2.2.symm.trans b.2.2
    have := Fintype.card_le_of_injective J hJinj
    have h6 : Fintype.card {u : Fin 3 → Bool // (∃ i, u i = true) ∧ (∃ i, u i = false)} = 6 := by decide
    rw [h6, Fintype.card_fin] at this
    omega
  · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hΦnc 0
    have hpq : p ≠ q := by
      intro e; rw [e, hq] at hp; exact Bool.false_ne_true hp
    have hx : ∀ x : X, x = p ∨ x = q := by
      intro x
      by_contra hc
      rw [not_or] at hc
      exact h3 ⟨p, q, x, hpq, Ne.symm hc.1, Ne.symm hc.2⟩
    have hne : ∀ j, Φ j p ≠ Φ j q := by
      intro j e
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hΦnc j
      have hall : ∀ x, Φ j x = Φ j p := fun x => by
        rcases hx x with rfl | rfl
        · rfl
        · exact e.symm
      rw [hall] at ha hb
      exact Bool.false_ne_true (hb.symm.trans ha)
    have hdet : ∀ j k, Φ j p = Φ k p → j = k := by
      intro j k e
      apply hΦinj
      funext x
      rcases hx x with rfl | rfl
      · exact e
      · have a := hne j
        have b := hne k
        revert a b e
        cases Φ j p <;> cases Φ k p <;> cases Φ j x <;> cases Φ k x <;> simp
    have h2 : Fintype.card (Fin 3) ≤ Fintype.card Bool :=
      Fintype.card_le_of_injective (fun j : Fin 3 => Φ (Fin.castSucc j) p)
        (fun j k e => Fin.castSucc_injective 3 (hdet _ _ e))
    simp at h2
end OMAAux_S_mo_365434

theorem OMA.solution : type_of% @OMA.S_mo_365434.main := by exact @OMAAux_S_mo_365434.main_aux
