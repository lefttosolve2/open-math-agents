import OMAReductions.R_wp_vertex_coloring_game_R1_H2_R2

-- Proof of wp-vertex-coloring-game.R1.H2.R2.H1
-- Credit: @nanami233333

open OMA.S_wp_vertex_coloring_game Function

private lemma color_eq_or_mem_range {k : ℕ} (e : Fin k ↪ Fin (k + 1)) {d : Fin (k + 1)}
    (hd : d ∉ Set.range e) (c' : Fin (k + 1)) :
    c' = d ∨ ∃ c : Fin k, e c = c' := by
  let S : Finset (Fin (k + 1)) := insert d (Finset.univ.map e)
  have hd_not : d ∉ Finset.univ.map e := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro c hc
    exact hd ⟨c, hc⟩
  have hcard : S.card = Fintype.card (Fin (k + 1)) := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hd_not, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
  have hmem : c' ∈ S := by rw [huniv]; exact Finset.mem_univ c'
  simp only [S, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and] at hmem
  exact hmem

private lemma ne_some_map {k : ℕ} {e : Fin k ↪ Fin (k + 1)} {d : Fin (k + 1)}
    (hd : d ∉ Set.range e) (o : Option (Fin k)) :
    Option.map e o ≠ some d := by
  cases o with
  | none => simp
  | some c =>
    intro h
    have : e c = d := Option.some.inj h
    exact hd ⟨c, this⟩

private lemma legal_transfer_s1 {n k : ℕ} {G : SimpleGraph (Fin n)} {s : Fin n → Option (Fin k)}
    {e : Fin k ↪ Fin (k + 1)} {v : Fin n} {d : Fin (k + 1)} (hd : d ∉ Set.range e)
    {c0 : Fin k} {w : Fin n} {c_col : Fin k}
    (hw : LegalMove G (update s v (some c0)) w c_col) :
    LegalMove G (update ((Option.map e) ∘ s) v (some d)) w (e c_col) := by
  have hwv : w ≠ v := by
    intro h
    have hnone := hw.1
    rw [h, update_self] at hnone
    simp at hnone
  refine ⟨?_, ?_⟩
  · rw [update_of_ne hwv]
    have hnone := hw.1
    rw [update_of_ne hwv] at hnone
    simp [hnone]
  · intro u hadj
    by_cases huv : u = v
    · rw [huv, update_self]
      intro h
      exact hd ⟨c_col, (Option.some.inj h).symm⟩
    · rw [update_of_ne huv]
      have hne := hw.2 u hadj
      rw [update_of_ne huv] at hne
      intro h
      simp only [comp_apply] at h
      cases hsu : s u with
      | none => rw [hsu] at h; simp at h
      | some cu =>
        rw [hsu] at h hne
        have heq : e cu = e c_col := Option.some.inj (by simpa using h)
        exact hne (congrArg some (e.injective heq))

private lemma legal_transfer_s2 {n k : ℕ} {G : SimpleGraph (Fin n)} {s : Fin n → Option (Fin k)}
    {e : Fin k ↪ Fin (k + 1)} {v x : Fin n} {d : Fin (k + 1)} (hd : d ∉ Set.range e)
    {c0 c1 : Fin k} {w : Fin n} {c_col : Fin k}
    (hw : LegalMove G (update (update s v (some c0)) x (some c1)) w c_col) :
    LegalMove G (update (update ((Option.map e) ∘ s) v (some d)) x (some (e c1))) w (e c_col) := by
  have hwx : w ≠ x := by
    intro h
    have hnone := hw.1
    rw [h, update_self] at hnone
    simp at hnone
  have hwv : w ≠ v := by
    intro h
    have hnone := hw.1
    rw [update_of_ne hwx, h, update_self] at hnone
    simp at hnone
  refine ⟨?_, ?_⟩
  · rw [update_of_ne hwx, update_of_ne hwv]
    have hnone := hw.1
    rw [update_of_ne hwx, update_of_ne hwv] at hnone
    simp [hnone]
  · intro u hadj
    by_cases hux : u = x
    · rw [hux, update_self]
      have hne := hw.2 u hadj
      rw [hux, update_self] at hne
      intro h
      exact hne (congrArg some (e.injective (Option.some.inj h)))
    · rw [update_of_ne hux]
      by_cases huv : u = v
      · rw [huv, update_self]
        intro h
        exact hd ⟨c_col, (Option.some.inj h).symm⟩
      · rw [update_of_ne huv]
        have hne := hw.2 u hadj
        rw [update_of_ne hux, update_of_ne huv] at hne
        intro h
        simp only [comp_apply] at h
        cases hsu : s u with
        | none => rw [hsu] at h; simp at h
        | some cu =>
          rw [hsu] at h hne
          have heq : e cu = e c_col := Option.some.inj (by simpa using h)
          exact hne (congrArg some (e.injective heq))

private lemma bob_reply_win {n k : ℕ} {G : SimpleGraph (Fin n)} {s : Fin n → Option (Fin k)}
    {e : Fin k ↪ Fin (k + 1)} {d : Fin (k + 1)} (hd : d ∉ Set.range e)
    {v x y z : Fin n} (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz_ne : y ≠ z) (hyz : G.Adj y z)
    (hsy : s y = none) (hsz : s z = none)
    (hother : ∀ w : Fin n, w ≠ v → w ≠ x → w ≠ y → w ≠ z → ∃ c, s w = some c)
    {c0 c1 : Fin k}
    (hwin2 : AliceWinsFrom G k .bob (update (update s v (some c0)) x (some c1)))
    {cb : Fin (k + 1)}
    (hcb : LegalMove G (update (update ((Option.map e) ∘ s) v (some d)) x (some (e c1))) y cb) :
    AliceWinsFrom G (k + 1) .alice
      (update (update (update ((Option.map e) ∘ s) v (some d)) x (some (e c1))) y (some cb)) := by
  let s1 := update s v (some c0)
  let s2 := update s1 x (some c1)
  let s' := update ((Option.map e) ∘ s) v (some d)
  let s'2 := update s' x (some (e c1))
  have hs2y : s2 y = none := by
    dsimp [s2, s1]
    rw [update_of_ne hxy.symm, update_of_ne hvy.symm]
    exact hsy
  have hs2z : s2 z = none := by
    dsimp [s2, s1]
    rw [update_of_ne hxz.symm, update_of_ne hvz.symm]
    exact hsz
  have hs'2z : s'2 z = none := by
    dsimp [s'2, s']
    rw [update_of_ne hxz.symm, update_of_ne hvz.symm]
    simp [hsz]
  have hs'2x : s'2 x = some (e c1) := by dsimp [s'2]; exact update_self _ _ _
  have hs'2v : s'2 v = some d := by
    dsimp [s'2, s']
    rw [update_of_ne hvx, update_self]
  have hready2 : NoBlockedVertex G s2 ∧
      ∀ w c, LegalMove G s2 w c → AliceWinsFrom G k .alice (update s2 w (some c)) := by
    cases hwin2 with
    | complete =>
      rename_i hfull
      obtain ⟨cy, hcy⟩ := hfull y
      change s2 y = some cy at hcy
      rw [hs2y] at hcy
      simp at hcy
    | bob _ hready hwin => exact ⟨hready, hwin⟩
  obtain ⟨cz0, hcz0⟩ := hready2.1 z hs2z
  have hca_ex : ∃ ca : Fin (k + 1), LegalMove G (update s'2 y (some cb)) z ca := by
    rcases color_eq_or_mem_range e hd cb with rfl | ⟨c, rfl⟩
    · refine ⟨e cz0, ?_, ?_⟩
      · rw [update_of_ne hyz_ne.symm]
        exact hs'2z
      · intro u hadj
        by_cases huy : u = y
        · rw [huy, update_self]
          intro h
          exact hd ⟨cz0, (Option.some.inj h).symm⟩
        · rw [update_of_ne huy]
          exact (legal_transfer_s2 hd hcz0).2 u hadj
    · by_cases hleg_c : LegalMove G s2 y c
      · have hwin3 := hready2.2 y c hleg_c
        have hready3 : NoBlockedVertex G (update s2 y (some c)) := by
          cases hwin3 with
          | complete =>
            rename_i hfull
            obtain ⟨cz, hcz⟩ := hfull z
            rw [update_of_ne hyz_ne.symm, hs2z] at hcz
            simp at hcz
          | alice _ hready _ _ _ _ => exact hready
        obtain ⟨cz, hcz⟩ := hready3 z (by rw [update_of_ne hyz_ne.symm]; exact hs2z)
        have hcz_ne_c : cz ≠ c := by
          have := hcz.2 y hyz.symm
          rw [update_self] at this
          intro heq
          exact this (congrArg some heq.symm)
        have hcz_s2 : LegalMove G s2 z cz := by
          refine ⟨hs2z, ?_⟩
          intro u hadj
          by_cases huy : u = y
          · rw [huy, hs2y]; simp
          · have := hcz.2 u hadj
            rwa [update_of_ne huy] at this
        refine ⟨e cz, ?_, ?_⟩
        · rw [update_of_ne hyz_ne.symm]; exact hs'2z
        · intro u hadj
          by_cases huy : u = y
          · rw [huy, update_self]
            intro h
            exact hcz_ne_c (e.injective (Option.some.inj h).symm)
          · rw [update_of_ne huy]
            exact (legal_transfer_s2 hd hcz_s2).2 u hadj
      · have hex_u : ∃ u, G.Adj y u ∧ s2 u = some c := by
          by_contra hno
          push Not at hno
          exact hleg_c ⟨hs2y, hno⟩
        obtain ⟨u, hyu, hsu⟩ := hex_u
        have hux : u ≠ x := by
          intro h
          rw [h] at hsu hyu
          have hc_eq : c = c1 := by
            dsimp [s2] at hsu
            rw [update_self] at hsu
            exact (Option.some.inj hsu).symm
          have hbad := hcb.2 x hyu
          change s'2 x ≠ some (e c) at hbad
          rw [hs'2x, hc_eq] at hbad
          exact hbad rfl
        have huv : u = v := by
          by_contra huv
          have hsu_s : s u = some c := by
            dsimp [s2, s1] at hsu
            rwa [update_of_ne hux, update_of_ne huv] at hsu
          have hbad := hcb.2 u hyu
          dsimp [s'2, s'] at hbad
          rw [update_of_ne hux, update_of_ne huv, comp_apply, hsu_s] at hbad
          exact hbad rfl
        have hc0 : c = c0 := by
          rw [huv] at hsu
          change s2 v = some c at hsu
          dsimp [s2, s1] at hsu
          rw [update_of_ne hvx, update_self] at hsu
          exact (Option.some.inj hsu).symm
        by_cases hvz_adj : G.Adj v z
        · have hcz0_ne : cz0 ≠ c0 := by
            have := hcz0.2 v hvz_adj.symm
            change s2 v ≠ some cz0 at this
            dsimp [s2, s1] at this
            rw [update_of_ne hvx, update_self] at this
            intro heq
            exact this (congrArg some heq.symm)
          refine ⟨e cz0, ?_, ?_⟩
          · rw [update_of_ne hyz_ne.symm]; exact hs'2z
          · intro u2 hadj2
            by_cases huy : u2 = y
            · rw [huy, update_self]
              intro h
              have : cz0 = c := e.injective (Option.some.inj h).symm
              exact hcz0_ne (this.trans hc0)
            · rw [update_of_ne huy]
              exact (legal_transfer_s2 hd hcz0).2 u2 hadj2
        · refine ⟨d, ?_, ?_⟩
          · rw [update_of_ne hyz_ne.symm]; exact hs'2z
          · intro u2 hadj2
            by_cases huy : u2 = y
            · rw [huy, update_self]
              intro h
              exact hd ⟨c, Option.some.inj h⟩
            · rw [update_of_ne huy]
              by_cases hux2 : u2 = x
              · rw [hux2, hs'2x]
                intro h
                exact hd ⟨c1, Option.some.inj h⟩
              · by_cases huv2 : u2 = v
                · rw [huv2] at hadj2
                  exact absurd hadj2.symm hvz_adj
                · dsimp [s'2, s']
                  rw [update_of_ne hux2, update_of_ne huv2, comp_apply]
                  exact ne_some_map hd (s u2)
  obtain ⟨ca, hca⟩ := hca_ex
  have hready3' : NoBlockedVertex G (update s'2 y (some cb)) := by
    intro w hw
    by_cases hwz : w = z
    · exact ⟨ca, hwz ▸ hca⟩
    · exfalso
      by_cases hwy : w = y
      · rw [hwy, update_self] at hw
        simp at hw
      · rw [update_of_ne hwy] at hw
        by_cases hwx : w = x
        · rw [hwx, hs'2x] at hw
          simp at hw
        · by_cases hwv : w = v
          · rw [hwv, hs'2v] at hw
            simp at hw
          · obtain ⟨cw, hcw⟩ := hother w hwv hwx hwy hwz
            dsimp [s'2, s'] at hw
            rw [update_of_ne hwx, update_of_ne hwv, comp_apply, hcw] at hw
            simp at hw
  have hfull : ∀ w : Fin n, ∃ c : Fin (k + 1),
      update (update s'2 y (some cb)) z (some ca) w = some c := by
    intro w
    by_cases hwz : w = z
    · exact ⟨ca, by rw [hwz, update_self]⟩
    · rw [update_of_ne hwz]
      by_cases hwy : w = y
      · exact ⟨cb, by rw [hwy, update_self]⟩
      · rw [update_of_ne hwy]
        by_cases hwx : w = x
        · exact ⟨e c1, by rw [hwx, hs'2x]⟩
        · by_cases hwv : w = v
          · exact ⟨d, by rw [hwv, hs'2v]⟩
          · obtain ⟨cw, hcw⟩ := hother w hwv hwx hwy hwz
            refine ⟨e cw, ?_⟩
            dsimp [s'2, s']
            rw [update_of_ne hwx, update_of_ne hwv, comp_apply, hcw]
            rfl
  exact AliceWinsFrom.alice _ hready3' z ca hca (AliceWinsFrom.complete _ _ hfull)

private lemma win_from_ordered {n k : ℕ} {G : SimpleGraph (Fin n)} {s : Fin n → Option (Fin k)}
    {e : Fin k ↪ Fin (k + 1)} {d : Fin (k + 1)} (hd : d ∉ Set.range e)
    {v x y z : Fin n} (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz_ne : y ≠ z) (hyz : G.Adj y z)
    (hsx : s x = none) (hsy : s y = none) (hsz : s z = none)
    (hother : ∀ w : Fin n, w ≠ v → w ≠ x → w ≠ y → w ≠ z → ∃ c, s w = some c)
    {c0 c1 : Fin k}
    (hready1 : NoBlockedVertex G (update s v (some c0)))
    (hleg1 : LegalMove G (update s v (some c0)) x c1)
    (hwin2 : AliceWinsFrom G k .bob (update (update s v (some c0)) x (some c1))) :
    AliceWinsFrom G (k + 1) .alice (update ((Option.map e) ∘ s) v (some d)) := by
  let s1 := update s v (some c0)
  let s2 := update s1 x (some c1)
  let s' := update ((Option.map e) ∘ s) v (some d)
  let s'2 := update s' x (some (e c1))
  have hready' : NoBlockedVertex G s' := by
    intro w hw
    have hwv : w ≠ v := by
      intro h
      dsimp [s'] at hw
      rw [h, update_self] at hw
      simp at hw
    have hsw : s1 w = none := by
      dsimp [s1]
      rw [update_of_ne hwv]
      dsimp [s'] at hw
      rw [update_of_ne hwv, comp_apply] at hw
      cases h : s w with
      | none => rfl
      | some cw => rw [h] at hw; simp at hw
    obtain ⟨cw, hcw⟩ := hready1 w hsw
    exact ⟨e cw, legal_transfer_s1 hd hcw⟩
  have hleg' : LegalMove G s' x (e c1) := legal_transfer_s1 hd hleg1
  have hready2 : NoBlockedVertex G s2 := by
    cases hwin2 with
    | complete =>
      rename_i hfull
      obtain ⟨cy, hcy⟩ := hfull y
      rw [update_of_ne hxy.symm, update_of_ne hvy.symm, hsy] at hcy
      simp at hcy
    | bob _ hready _ => exact hready
  have hready'2 : NoBlockedVertex G s'2 := by
    intro w hw
    have hwx : w ≠ x := by
      intro h
      dsimp [s'2] at hw
      rw [h, update_self] at hw
      simp at hw
    have hwv : w ≠ v := by
      intro h
      dsimp [s'2, s'] at hw
      rw [update_of_ne hwx, h, update_self] at hw
      simp at hw
    have hsw : s2 w = none := by
      dsimp [s2, s1]
      rw [update_of_ne hwx, update_of_ne hwv]
      dsimp [s'2, s'] at hw
      rw [update_of_ne hwx, update_of_ne hwv, comp_apply] at hw
      cases h : s w with
      | none => rfl
      | some cw => rw [h] at hw; simp at hw
    obtain ⟨cw, hcw⟩ := hready2 w hsw
    exact ⟨e cw, legal_transfer_s2 hd hcw⟩
  refine AliceWinsFrom.alice _ hready' x (e c1) hleg' ?_
  refine AliceWinsFrom.bob _ hready'2 ?_
  intro w cb hcb
  have hwx : w ≠ x := by
    intro h
    have hn := hcb.1
    rw [h, update_self] at hn
    simp at hn
  have hwv : w ≠ v := by
    intro h
    have hn := hcb.1
    rw [update_of_ne hwx, h, update_self] at hn
    simp at hn
  have hwyz : w = y ∨ w = z := by
    by_contra hno
    push Not at hno
    obtain ⟨cw, hcw⟩ := hother w hwv hwx hno.1 hno.2
    have hn := hcb.1
    rw [update_of_ne hwx, update_of_ne hwv, comp_apply, hcw] at hn
    simp at hn
  rcases hwyz with rfl | rfl
  · exact bob_reply_win hd hvx hvy hvz hxy hxz hyz_ne hyz hsy hsz hother hwin2 hcb
  · exact bob_reply_win hd hvx hvz hvy hxz hxy hyz_ne.symm hyz.symm hsz hsy
      (fun u h1 h2 h3 h4 => hother u h1 h2 h4 h3) hwin2 hcb

theorem OMA.solution : OMA.R_wp_vertex_coloring_game_R1_H2_R2.H1 := by
  intro n k G _ _ s _ _ hbob e v d hv hd hcard htri
  obtain ⟨x, y, z, hxv, hyv, hzv, hsx, hsy, hsz, hxy_adj, hyz_adj, hzx_adj⟩ := htri
  have hxy : x ≠ y := G.ne_of_adj hxy_adj
  have hyz_ne : y ≠ z := G.ne_of_adj hyz_adj
  have hxz : x ≠ z := (G.ne_of_adj hzx_adj).symm
  have hsub : ({v, x, y, z} : Finset (Fin n)) ⊆ Finset.univ.filter (fun w => s w = none) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hfour : ({v, x, y, z} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz_ne]
    · simp [hxy, hxz]
    · simp [hxv.symm, hyv.symm, hzv.symm]
  have heq_set : ({v, x, y, z} : Finset (Fin n)) = Finset.univ.filter (fun w => s w = none) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hother : ∀ w : Fin n, w ≠ v → w ≠ x → w ≠ y → w ≠ z → ∃ c, s w = some c := by
    intro w h1 h2 h3 h4
    have hnot : w ∉ Finset.univ.filter (fun u => s u = none) := by
      rw [← heq_set]
      simp [h1, h2, h3, h4]
    rw [Finset.mem_filter] at hnot
    cases hsw : s w with
    | none => exact absurd ⟨Finset.mem_univ w, hsw⟩ hnot
    | some c => exact ⟨c, rfl⟩
  have hready_s : NoBlockedVertex G s ∧
      ∀ w c, LegalMove G s w c → AliceWinsFrom G k .alice (update s w (some c)) := by
    cases hbob with
    | complete =>
      rename_i hfull
      obtain ⟨cv, hcv⟩ := hfull v
      rw [hv] at hcv
      simp at hcv
    | bob _ hready hwin => exact ⟨hready, hwin⟩
  obtain ⟨c0, hc0⟩ := hready_s.1 v hv
  have hwin1 := hready_s.2 v c0 hc0
  have hstep1 : ∃ (hready1 : NoBlockedVertex G (update s v (some c0)))
      (u : Fin n) (c1 : Fin k) (hleg1 : LegalMove G (update s v (some c0)) u c1),
      AliceWinsFrom G k .bob (update (update s v (some c0)) u (some c1)) := by
    cases hwin1 with
    | complete =>
      rename_i hfull
      obtain ⟨cx, hcx⟩ := hfull x
      rw [update_of_ne hxv, hsx] at hcx
      simp at hcx
    | alice _ hready u c1 hleg hwin => exact ⟨hready, u, c1, hleg, hwin⟩
  obtain ⟨hready1, u, c1, hleg1, hwin2⟩ := hstep1
  have huv : u ≠ v := by
    intro h
    have hn := hleg1.1
    rw [h, update_self] at hn
    simp at hn
  have huxyz : u = x ∨ u = y ∨ u = z := by
    have hsu : s u = none := by
      have hn := hleg1.1
      rwa [update_of_ne huv] at hn
    have hmem : u ∈ Finset.univ.filter (fun w => s w = none) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsu⟩
    rw [← heq_set] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, huv, false_or] at hmem
    exact hmem
  rcases huxyz with rfl | rfl | rfl
  · exact win_from_ordered hd hxv.symm hyv.symm hzv.symm hxy hxz hyz_ne hyz_adj
      hsx hsy hsz hother hready1 hleg1 hwin2
  · exact win_from_ordered hd hyv.symm hzv.symm hxv.symm hyz_ne hxy.symm hxz.symm hzx_adj
      hsy hsz hsx (fun w h1 h2 h3 h4 => hother w h1 h4 h2 h3) hready1 hleg1 hwin2
  · exact win_from_ordered hd hzv.symm hxv.symm hyv.symm hxz.symm hyz_ne.symm hxy hxy_adj
      hsz hsx hsy (fun w h1 h2 h3 h4 => hother w h1 h3 h4 h2) hready1 hleg1 hwin2
