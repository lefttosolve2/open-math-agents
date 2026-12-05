import OMAReductions.R_wp_kusner_conjecture_R2

open OMA.S_wp_kusner_conjecture

namespace OMA_Kusner_R2_H1

private lemma telescope_fin {k : ℕ} (t : Fin k → ℝ) :
    ∀ p q : ℕ, (hpq : p ≤ q) → ∀ (hq : q < k),
      ∑ m ∈ Finset.Ico p q,
        (if h : m + 1 < k then t ⟨m + 1, h⟩ - t ⟨m, by omega⟩ else 0) =
      t ⟨q, hq⟩ - t ⟨p, by omega⟩ := by
  intro p q hpq hq
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    rw [Finset.sum_Ico_succ_top hpq, ih (by omega), dif_pos hq]
    ring

private lemma abs_sub_eq_sum_cuts (T : Finset ℝ) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    let k := T.card
    let t : Fin k ↪o ℝ := T.orderEmbOfFin rfl
    |a - b| = ∑ m : Fin (k - 1),
      (t ⟨m.1 + 1, by omega⟩ - t ⟨m.1, by omega⟩) *
        (if (a ≤ t ⟨m.1, by omega⟩ ↔ b ≤ t ⟨m.1, by omega⟩) then (0 : ℝ) else 1) := by
  intro k t
  have hmem : ∀ x ∈ T, ∃ idx : Fin k, t idx = x := by
    intro x hx
    have hrange : Set.range t = (T : Set ℝ) := Finset.range_orderEmbOfFin T rfl
    have : x ∈ Set.range t := by rw [hrange]; exact hx
    exact this
  obtain ⟨p, rfl⟩ := hmem a ha
  obtain ⟨q, rfl⟩ := hmem b hb
  have hsymm : ∀ (p q : Fin k), p.1 ≤ q.1 →
      |t p - t q| = ∑ m : Fin (k - 1),
        (t ⟨m.1 + 1, by omega⟩ - t ⟨m.1, by omega⟩) *
          (if (t p ≤ t ⟨m.1, by omega⟩ ↔ t q ≤ t ⟨m.1, by omega⟩) then (0 : ℝ) else 1) := by
    intro p q hpq
    have htpq : t p ≤ t q := t.monotone (Fin.mk_le_mk.mpr hpq)
    rw [abs_of_nonpos (sub_nonpos.mpr htpq), neg_sub]
    have hterm : ∀ m : Fin (k - 1),
        (t ⟨m.1 + 1, by omega⟩ - t ⟨m.1, by omega⟩) *
          (if (t p ≤ t ⟨m.1, by omega⟩ ↔ t q ≤ t ⟨m.1, by omega⟩) then (0 : ℝ) else 1) =
        if m.1 ∈ Finset.Ico p.1 q.1 then (t ⟨m.1 + 1, by omega⟩ - t ⟨m.1, by omega⟩) else 0 := by
      intro m
      have h1 : t p ≤ t ⟨m.1, by omega⟩ ↔ p.1 ≤ m.1 := by
        rw [t.le_iff_le]; exact Iff.rfl
      have h2 : t q ≤ t ⟨m.1, by omega⟩ ↔ q.1 ≤ m.1 := by
        rw [t.le_iff_le]; exact Iff.rfl
      by_cases hm : m.1 ∈ Finset.Ico p.1 q.1
      · rw [if_pos hm]
        rw [Finset.mem_Ico] at hm
        have hnot : ¬ (t p ≤ t ⟨m.1, by omega⟩ ↔ t q ≤ t ⟨m.1, by omega⟩) := by
          rw [h1, h2]; omega
        rw [if_neg hnot, mul_one]
      · rw [if_neg hm]
        rw [Finset.mem_Ico] at hm
        have hiff : t p ≤ t ⟨m.1, by omega⟩ ↔ t q ≤ t ⟨m.1, by omega⟩ := by
          rw [h1, h2]; omega
        rw [if_pos hiff, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hbij : ∑ m ∈ Finset.univ.filter (fun m : Fin (k - 1) => m.1 ∈ Finset.Ico p.1 q.1),
          (t ⟨m.1 + 1, by omega⟩ - t ⟨m.1, by omega⟩) =
        ∑ m ∈ Finset.Ico p.1 q.1,
          (if h : m + 1 < k then t ⟨m + 1, h⟩ - t ⟨m, by omega⟩ else 0) := by
      refine Finset.sum_nbij (fun m : Fin (k - 1) => m.1) ?_ ?_ ?_ ?_
      · intro m hm; exact (Finset.mem_filter.mp hm).2
      · intro m1 _ m2 _ h; exact Fin.ext h
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        have hlt : m < k - 1 := by omega
        exact ⟨⟨m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      · intro m hm
        have hlt : m.1 + 1 < k := by omega
        rw [dif_pos hlt]
    rw [hbij, telescope_fin (fun j => t j) p.1 q.1 hpq q.2]
  rcases le_total p.1 q.1 with hpq | hqp
  · exact hsymm p q hpq
  · rw [abs_sub_comm, hsymm q p hqp]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    by_cases h1 : t p ≤ t ⟨m.1, by omega⟩ <;> by_cases h2 : t q ≤ t ⟨m.1, by omega⟩ <;> simp [h1, h2]

private lemma sum_abs_mul_eq_zero_of_cuts {α : Type*} [DecidableEq α]
    (S : Finset α) (g : α → ℝ) (v : α → ℝ)
    (hsum0 : ∑ x ∈ S, v x = 0)
    (hcuts : ∀ m : Fin ((S.image g).card - 1),
      ∑ x ∈ S.filter (fun x => g x ≤ (S.image g).orderEmbOfFin rfl ⟨m.1, by omega⟩), v x = 0) :
    ∀ y ∈ S, ∑ x ∈ S, |g x - g y| * v x = 0 := by
  classical
  intro y hy
  set T : Finset ℝ := S.image g
  set k : ℕ := T.card
  set t : Fin k ↪o ℝ := T.orderEmbOfFin rfl
  have hterm : ∀ x ∈ S, |g x - g y| * v x =
      ∑ m : Fin (k - 1),
        (t ⟨m.1 + 1, by omega⟩ - t ⟨m.1, by omega⟩) *
          ((if (g x ≤ t ⟨m.1, by omega⟩ ↔ g y ≤ t ⟨m.1, by omega⟩) then (0 : ℝ) else 1) * v x) := by
    intro x hx
    rw [abs_sub_eq_sum_cuts T (Finset.mem_image_of_mem g hx) (Finset.mem_image_of_mem g hy)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.mul_sum]
  have hinner : ∑ x ∈ S,
      (if (g x ≤ t ⟨m.1, by omega⟩ ↔ g y ≤ t ⟨m.1, by omega⟩) then (0 : ℝ) else 1) * v x = 0 := by
    by_cases hgy : g y ≤ t ⟨m.1, by omega⟩
    · have heq : ∑ x ∈ S,
          (if (g x ≤ t ⟨m.1, by omega⟩ ↔ g y ≤ t ⟨m.1, by omega⟩) then (0 : ℝ) else 1) * v x =
          ∑ x ∈ S.filter (fun x => ¬ g x ≤ t ⟨m.1, by omega⟩), v x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hgx : g x ≤ t ⟨m.1, by omega⟩ <;> simp [hgy, hgx]
      rw [heq]
      have hsplit := Finset.sum_filter_add_sum_filter_not S (fun x => g x ≤ t ⟨m.1, by omega⟩) v
      have hcm := hcuts m
      linarith
    · have heq : ∑ x ∈ S,
          (if (g x ≤ t ⟨m.1, by omega⟩ ↔ g y ≤ t ⟨m.1, by omega⟩) then (0 : ℝ) else 1) * v x =
          ∑ x ∈ S.filter (fun x => g x ≤ t ⟨m.1, by omega⟩), v x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hgx : g x ≤ t ⟨m.1, by omega⟩ <;> simp [hgy, hgx]
      rw [heq]
      exact hcuts m
  rw [hinner, mul_zero]

end OMA_Kusner_R2_H1

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R2.H1 := by
  classical
  open OMA_Kusner_R2_H1 in
  intro d S hr i
  by_cases hsmall : S.card ≤ 2
  · omega
  · obtain ⟨r, hreq⟩ := hr
    have hS3 : 3 ≤ S.card := by omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hr_pos : 0 < r := by
      have h1 : 1 < S.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
      rw [← hreq x hx y hy hxy]
      unfold l1dist
      have hdiff : ∃ j : Fin d, x j ≠ y j := by
        by_contra hall
        push_neg at hall
        exact hxy (funext hall)
      obtain ⟨j₀, hj₀⟩ := hdiff
      have hpos0 : 0 < |x j₀ - y j₀| := abs_pos.mpr (sub_ne_zero.mpr hj₀)
      exact lt_of_lt_of_le hpos0
        (Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀))
    have hr_ne : r ≠ 0 := hr_pos.ne'
    let K : Fin d → ℕ := fun j => (S.image (fun x => x j)).card - 1
    let T : Fin d → Finset ℝ := fun j => S.image (fun x => x j)
    let emb : ∀ j : Fin d, Fin (T j).card ↪o ℝ := fun j => (T j).orderEmbOfFin rfl
    have hTi_ne : (T i).Nonempty := hSne.image _
    have hTi_pos : 0 < (T i).card := Finset.card_pos.mpr hTi_ne
    have hmin_mem : emb i ⟨0, hTi_pos⟩ ∈ T i := by
      have hrange : Set.range (emb i) = (T i : Set ℝ) := Finset.range_orderEmbOfFin (T i) rfl
      rw [← SetLike.mem_coe, ← hrange]
      exact ⟨⟨0, hTi_pos⟩, rfl⟩
    obtain ⟨x_min, hx_min_mem, hx_min_eq⟩ := Finset.mem_image.mp hmin_mem
    let Idx := Unit ⊕ Unit ⊕ (Σ j : {j : Fin d // j ≠ i}, Fin (K j.1))
    let Ψ : (S → ℝ) →ₗ[ℝ] (Idx → ℝ) :=
      { toFun := fun v idx =>
          match idx with
          | Sum.inl () => ∑ x : S, v x
          | Sum.inr (Sum.inl ()) => v ⟨x_min, hx_min_mem⟩
          | Sum.inr (Sum.inr ⟨j, m⟩) =>
              ∑ x ∈ Finset.univ.filter (fun x : S => x.1 j.1 ≤ emb j.1 ⟨m.1, lt_of_lt_of_le m.isLt (Nat.sub_le _ 1)⟩), v x
        map_add' := fun v w => by
          ext idx
          rcases idx with ⟨⟩ | ⟨⟨⟩ | ⟨j, m⟩⟩ <;> simp [Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext idx
          rcases idx with ⟨⟩ | ⟨⟨⟩ | ⟨j, m⟩⟩ <;> simp [Finset.mul_sum] }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsum0 : ∑ x : S, v x = 0 := congrFun hv (Sum.inl ())
      have hmin0 : v ⟨x_min, hx_min_mem⟩ = 0 := congrFun hv (Sum.inr (Sum.inl ()))
      let vExt : (Fin d → ℝ) → ℝ := fun x => if hx : x ∈ S then v ⟨x, hx⟩ else 0
      have hsum0_S : ∑ x ∈ S, vExt x = 0 := by
        rw [← hsum0, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun x _ => by simp [vExt, x.2]
      have hother' : ∀ j : Fin d, j ≠ i → ∀ y ∈ S, ∑ x ∈ S, |x j - y j| * vExt x = 0 := by
        intro j hji y hy
        refine sum_abs_mul_eq_zero_of_cuts S (fun x => x j) vExt hsum0_S ?_ y hy
        intro m
        have hcm : ∑ x ∈ Finset.univ.filter (fun x : S => x.1 j ≤ emb j ⟨m.1, lt_of_lt_of_le m.isLt (Nat.sub_le _ 1)⟩), v x = 0 :=
          congrFun hv (Sum.inr (Sum.inr ⟨⟨j, hji⟩, m⟩))
        rw [← hcm, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [emb, T]
        simp [vExt, x.2]
      -- For every y ∈ S, ∑_{x ∈ S} |x i - y i| * vExt x = -r * vExt y
      let f : ℝ → ℝ := fun u => ∑ x ∈ S, |u - x i| * vExt x
      have hf_at : ∀ y ∈ S, f (y i) = -r * vExt y := by
        intro y hy
        have htotal : ∑ x ∈ S, l1dist x y * vExt x = -r * vExt y := by
          have hterm : ∀ x ∈ S, l1dist x y * vExt x = (r - if x = y then r else 0) * vExt x := by
            intro x hx
            by_cases hxy : x = y
            · subst hxy; simp [l1dist]
            · rw [hreq x hx y hy hxy, if_neg hxy, sub_zero]
          rw [Finset.sum_congr rfl hterm]
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0_S, mul_zero, zero_sub]
          have hsing : ∑ x ∈ S, (if x = y then r else 0) * vExt x = r * vExt y := by
            rw [Finset.sum_eq_single y]
            · simp
            · intro x _ hxy; simp [hxy]
            · intro h; exact absurd hy h
          rw [hsing, neg_mul]
        have hsplit : ∑ x ∈ S, l1dist x y * vExt x = ∑ j : Fin d, ∑ x ∈ S, |x j - y j| * vExt x := by
          simp_rw [l1dist, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hsplit] at htotal
        have honly : ∑ j : Fin d, ∑ x ∈ S, |x j - y j| * vExt x = ∑ x ∈ S, |x i - y i| * vExt x := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji; exact hother' j hji y hy
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [honly] at htotal
        calc f (y i) = ∑ x ∈ S, |y i - x i| * vExt x := rfl
          _ = ∑ x ∈ S, |x i - y i| * vExt x := Finset.sum_congr rfl fun x _ => by rw [abs_sub_comm]
          _ = -r * vExt y := htotal
      have hind : ∀ a : ℕ, ∀ ha : a < (T i).card,
          f (emb i ⟨a, ha⟩) = 0 ∧
          ∑ x ∈ S.filter (fun x => x i ≤ emb i ⟨a, ha⟩), vExt x = 0 := by
        intro a
        induction a with
        | zero =>
          intro ha
          have hf0 : f (emb i ⟨0, ha⟩) = 0 := by
            rw [← hx_min_eq, hf_at x_min hx_min_mem]
            simp [vExt, hx_min_mem, hmin0]
          refine ⟨hf0, Finset.sum_eq_zero fun x hx => ?_⟩
          have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
          have hxle : x i ≤ emb i ⟨0, ha⟩ := (Finset.mem_filter.mp hx).2
          have hxge : emb i ⟨0, ha⟩ ≤ x i := by
            have hmem : x i ∈ Set.range (emb i) := by
              rw [Finset.range_orderEmbOfFin (T i) rfl]
              exact Finset.mem_image_of_mem _ hxS
            obtain ⟨q, hq⟩ := hmem
            rw [← hq]
            exact (emb i).monotone (Fin.mk_le_mk.mpr (Nat.zero_le q.1))
          have hxeq : x i = emb i ⟨0, ha⟩ := le_antisymm hxle hxge
          have hmul0 : -r * vExt x = 0 := by rw [← hf_at x hxS, hxeq, hf0]
          exact (mul_eq_zero.mp hmul0).resolve_left (neg_ne_zero.mpr hr_ne)
        | succ a ih =>
          intro ha1
          obtain ⟨hfa, hsuma⟩ := ih (by omega)
          set u₀ : ℝ := emb i ⟨a, by omega⟩
          set u₁ : ℝ := emb i ⟨a + 1, ha1⟩
          have hu01 : u₀ ≤ u₁ := (emb i).monotone (Fin.mk_le_mk.mpr (Nat.le_succ a))
          have hdiff : f u₁ - f u₀ =
              (u₁ - u₀) * ((∑ x ∈ S.filter (fun x => x i ≤ u₀), vExt x) -
                (∑ x ∈ S.filter (fun x => ¬ x i ≤ u₀), vExt x)) := by
            dsimp only [f]
            rw [← Finset.sum_sub_distrib]
            have hpt : ∀ x ∈ S, |u₁ - x i| * vExt x - |u₀ - x i| * vExt x =
                (u₁ - u₀) * (if x i ≤ u₀ then vExt x else -vExt x) := by
              intro x hx
              by_cases hle : x i ≤ u₀
              · rw [if_pos hle, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
                ring
              · rw [if_neg hle]
                have hge1 : u₁ ≤ x i := by
                  have hmem : x i ∈ Set.range (emb i) := by
                    rw [Finset.range_orderEmbOfFin (T i) rfl]
                    exact Finset.mem_image_of_mem _ hx
                  obtain ⟨q, hq⟩ := hmem
                  have hqa : a < q.1 := by
                    by_contra hnot
                    apply hle
                    rw [← hq]
                    exact (emb i).monotone (Fin.mk_le_mk.mpr (by omega))
                  rw [← hq]
                  exact (emb i).monotone (Fin.mk_le_mk.mpr (by omega))
                rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
                ring
            rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
            congr 1
            have h1 := Finset.sum_filter_add_sum_filter_not S (fun x => x i ≤ u₀)
              (fun x => if x i ≤ u₀ then vExt x else -vExt x)
            rw [← h1, sub_eq_add_neg]
            congr 1
            · refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
            · rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          have hsum_not : ∑ x ∈ S.filter (fun x => ¬ x i ≤ u₀), vExt x = 0 := by
            have hsp := Finset.sum_filter_add_sum_filter_not S (fun x => x i ≤ u₀) vExt
            linarith
          have hf1 : f u₁ = 0 := by
            rw [hsuma, hsum_not, sub_self, mul_zero] at hdiff
            linarith
          refine ⟨hf1, ?_⟩
          have hunion : S.filter (fun x => x i ≤ u₁) =
              S.filter (fun x => x i ≤ u₀) ∪ S.filter (fun x => x i = u₁) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hxS, hxle⟩
              by_cases hle0 : x i ≤ u₀
              · exact Or.inl ⟨hxS, hle0⟩
              · right
                refine ⟨hxS, le_antisymm hxle ?_⟩
                have hmem : x i ∈ Set.range (emb i) := by
                  rw [Finset.range_orderEmbOfFin (T i) rfl]
                  exact Finset.mem_image_of_mem _ hxS
                obtain ⟨q, hq⟩ := hmem
                have hqa : a < q.1 := by
                  by_contra hnot
                  apply hle0
                  rw [← hq]
                  exact (emb i).monotone (Fin.mk_le_mk.mpr (by omega))
                rw [← hq]
                exact (emb i).monotone (Fin.mk_le_mk.mpr (by omega))
            · rintro (⟨hxS, hxle0⟩ | ⟨hxS, hxeq⟩)
              · exact ⟨hxS, le_trans hxle0 hu01⟩
              · exact ⟨hxS, hxeq.le⟩
          have hdisj : Disjoint (S.filter (fun x => x i ≤ u₀)) (S.filter (fun x => x i = u₁)) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            have hlt : u₀ < u₁ := (emb i).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a))
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            linarith
          rw [hunion, Finset.sum_union hdisj, hsuma, zero_add]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
          have hxeq : x i = u₁ := (Finset.mem_filter.mp hx).2
          have hmul0 : -r * vExt x = 0 := by rw [← hf_at x hxS, hxeq, hf1]
          exact (mul_eq_zero.mp hmul0).resolve_left (neg_ne_zero.mpr hr_ne)
      ext ⟨y, hy⟩
      have hmem : y i ∈ Set.range (emb i) := by
        rw [Finset.range_orderEmbOfFin (T i) rfl]
        exact Finset.mem_image_of_mem _ hy
      obtain ⟨q, hq⟩ := hmem
      have hfq : f (y i) = 0 := by rw [← hq]; exact (hind q.1 q.2).1
      have hmul0 : -r * vExt y = 0 := by rw [← hf_at y hy, hfq]
      have hvy : vExt y = 0 := (mul_eq_zero.mp hmul0).resolve_left (neg_ne_zero.mpr hr_ne)
      simpa [vExt, hy] using hvy
    have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    have hcard_idx : Fintype.card Idx = 2 + ∑ j ∈ Finset.univ.erase i, K j := by
      dsimp only [Idx]
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have hsum_eq : ∑ j : {j : Fin d // j ≠ i}, K j.1 = ∑ j ∈ Finset.univ.erase i, K j := by
        refine Finset.sum_nbij (fun j => j.1) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
        · intro j1 _ j2 _ h; exact Subtype.ext h
        · intro j hj
          exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]; omega
    rw [hcard_idx] at hle
    exact hle
