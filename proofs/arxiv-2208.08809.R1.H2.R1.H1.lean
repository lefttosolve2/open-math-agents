import OMAReductions.R_arxiv_2208_08809_R1_H2_R1

/-!
# Opposition constraints with a prescribed bit and local completion

Credit: @tyagishubham177
The matching definition and first two lemmas below are @Cameron-Lyons's
accepted proof helpers from opg-strong-colorability.R1.H1.R1.H1.
The source lines precede each declaration. We use a simultaneous
complementation to satisfy the prescribed bit, then choose the local
values before specializing to their joint completion.
-/

namespace DoubledGraphOpposition

open SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/opg-strong-colorability.R1.H1.R1.H1.lean#L31-L32 (via LTS Wiki)
private def IsMatching {W : Type*} (M : SimpleGraph W) : Prop :=
  ∀ u v w : W, M.Adj u v → M.Adj u w → v = w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/opg-strong-colorability.R1.H1.R1.H1.lean#L35-L79 (via LTS Wiki)
private lemma altWalk_ne_odd {W : Type*} (p₁ p₂ : W → W)
    (h1_inv : ∀ x, p₁ (p₁ x) = x) (h2_inv : ∀ x, p₂ (p₂ x) = x)
    (h1_ne : ∀ x, p₁ x ≠ x) (h2_ne : ∀ x, p₂ x ≠ x)
    (v₀ : W) :
    let b : ℕ → W := Nat.rec v₀ (fun k x => if Even k then p₁ x else p₂ x)
    ∀ t i : ℕ, b i ≠ b (i + 2 * t + 1) := by
  intro b t
  have hb_even : ∀ k, Even k → b (k + 1) = p₁ (b k) := fun k hk => by
    change (if Even k then p₁ (b k) else p₂ (b k)) = p₁ (b k)
    rw [if_pos hk]
  have hb_odd : ∀ k, ¬ Even k → b (k + 1) = p₂ (b k) := fun k hk => by
    change (if Even k then p₁ (b k) else p₂ (b k)) = p₂ (b k)
    rw [if_neg hk]
  induction t with
  | zero =>
    intro i hEq
    by_cases hi : Even i
    · rw [show i + 2 * 0 + 1 = i + 1 by omega, hb_even i hi] at hEq
      exact h1_ne (b i) hEq.symm
    · rw [show i + 2 * 0 + 1 = i + 1 by omega, hb_odd i hi] at hEq
      exact h2_ne (b i) hEq.symm
  | succ t ih =>
    intro i hEq
    have hidx : i + 2 * (t + 1) + 1 = (i + 2 * t + 2) + 1 := by omega
    by_cases hi : Even i
    · have hi2 : Even (i + 2 * t + 2) := by
        rcases hi with ⟨m, rfl⟩
        exact ⟨m + t + 1, by omega⟩
      have h1 : b (i + 1) = p₁ (b i) := hb_even i hi
      have h2 : b (i + 2 * (t + 1) + 1) = p₁ (b (i + 2 * t + 2)) := by
        rw [hidx, hb_even _ hi2]
      have hstep : b (i + 1) = b (i + 2 * t + 2) := by
        rw [h1, hEq, h2, h1_inv]
      exact ih (i + 1) (by simpa [show i + 1 + 2 * t + 1 = i + 2 * t + 2 by omega] using hstep)
    · have hi2 : ¬ Even (i + 2 * t + 2) := by
        intro he
        apply hi
        rcases he with ⟨m, hm⟩
        exact ⟨m - t - 1, by omega⟩
      have h1 : b (i + 1) = p₂ (b i) := hb_odd i hi
      have h2 : b (i + 2 * (t + 1) + 1) = p₂ (b (i + 2 * t + 2)) := by
        rw [hidx, hb_odd _ hi2]
      have hstep : b (i + 1) = b (i + 2 * t + 2) := by
        rw [h1, hEq, h2, h2_inv]
      exact ih (i + 1) (by simpa [show i + 1 + 2 * t + 1 = i + 2 * t + 2 by omega] using hstep)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/opg-strong-colorability.R1.H1.R1.H1.lean#L82-L365 (via LTS Wiki)
private lemma union_matchings_two_colorable_on {W : Type} [DecidableEq W]
    (M₁ M₂ : SimpleGraph W) (hM₁ : IsMatching M₁) (hM₂ : IsMatching M₂) :
    ∀ n : ℕ, ∀ S : Finset W, S.card = n →
      ∃ f : W → Bool,
        (∀ u ∈ S, ∀ v ∈ S, M₁.Adj u v → f u ≠ f v) ∧
        (∀ u ∈ S, ∀ v ∈ S, M₂.Adj u v → f u ≠ f v) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard
    by_cases hS : S = ∅
    · subst hS
      exact ⟨fun _ => false, by simp, by simp⟩
    -- Check if some vertex in S has at most 1 neighbor in S under M₁ ∨ M₂
    by_cases hlow : ∃ v₀ ∈ S, (S.filter fun u => M₁.Adj v₀ u ∨ M₂.Adj v₀ u).card ≤ 1
    · obtain ⟨v₀, hv₀, hdeg1⟩ := hlow
      have her_lt : (S.erase v₀).card < n := by
        rw [Finset.card_erase_of_mem hv₀, hcard]
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        omega
      obtain ⟨f, hf₁, hf₂⟩ := ih (S.erase v₀).card her_lt (S.erase v₀) rfl
      let N : Finset W := S.filter (fun u => M₁.Adj v₀ u ∨ M₂.Adj v₀ u)
      have huniq : ∀ u ∈ N, ∀ w ∈ N, u = w := fun u hu w hw =>
        Finset.card_le_one.mp hdeg1 u hu w hw
      by_cases hN : N.Nonempty
      · obtain ⟨w, hwN⟩ := hN
        let f' : W → Bool := fun u => if u = v₀ then !f w else f u
        have hw_ne : w ≠ v₀ := by
          rcases (Finset.mem_filter.mp hwN).2 with h1 | h2
          · exact h1.ne.symm
          · exact h2.ne.symm
        refine ⟨f', ?_, ?_⟩
        · intro u hu v hv huv
          by_cases hu0 : u = v₀
          · subst hu0
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inl huv⟩
            have hvw : v = w := huniq v hvN w hwN
            subst hvw
            simp [f', hw_ne]
          · by_cases hv0 : v = v₀
            · subst hv0
              have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inl huv.symm⟩
              have huw : u = w := huniq u huN w hwN
              subst huw
              simp [f', hw_ne]
            · simp only [f', if_neg hu0, if_neg hv0]
              exact hf₁ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
        · intro u hu v hv huv
          by_cases hu0 : u = v₀
          · subst hu0
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inr huv⟩
            have hvw : v = w := huniq v hvN w hwN
            subst hvw
            simp [f', hw_ne]
          · by_cases hv0 : v = v₀
            · subst hv0
              have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inr huv.symm⟩
              have huw : u = w := huniq u huN w hwN
              subst huw
              simp [f', hw_ne]
            · simp only [f', if_neg hu0, if_neg hv0]
              exact hf₂ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
      · rw [Finset.not_nonempty_iff_eq_empty] at hN
        refine ⟨f, ?_, ?_⟩
        · intro u hu v hv huv
          have hu0 : u ≠ v₀ := by
            rintro rfl
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inl huv⟩
            rw [hN] at hvN; exact Finset.notMem_empty v hvN
          have hv0 : v ≠ v₀ := by
            rintro rfl
            have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inl huv.symm⟩
            rw [hN] at huN; exact Finset.notMem_empty u huN
          exact hf₁ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
        · intro u hu v hv huv
          have hu0 : u ≠ v₀ := by
            rintro rfl
            have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, Or.inr huv⟩
            rw [hN] at hvN; exact Finset.notMem_empty v hvN
          have hv0 : v ≠ v₀ := by
            rintro rfl
            have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, Or.inr huv.symm⟩
            rw [hN] at huN; exact Finset.notMem_empty u huN
          exact hf₂ u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
    · -- Every vertex in S has ≥ 2 neighbors in S under M₁ ∨ M₂, hence exact M₁- and M₂-partners in S
      push Not at hlow
      have hpartners : ∀ v ∈ S, (∃ u₁ ∈ S, M₁.Adj v u₁) ∧ (∃ u₂ ∈ S, M₂.Adj v u₂) := by
        intro v hv
        have hgt1 : 1 < (S.filter fun u => M₁.Adj v u ∨ M₂.Adj v u).card := hlow v hv
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
        obtain ⟨haS, ha_adj⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbS, hb_adj⟩ := Finset.mem_filter.mp hb
        rcases ha_adj with ha1 | ha2 <;> rcases hb_adj with hb1 | hb2
        · exact False.elim (hab (hM₁ v a b ha1 hb1))
        · exact ⟨⟨a, haS, ha1⟩, ⟨b, hbS, hb2⟩⟩
        · exact ⟨⟨b, hbS, hb1⟩, ⟨a, haS, ha2⟩⟩
        · exact False.elim (hab (hM₂ v a b ha2 hb2))
      -- Define involutions p₁, p₂ on W (equal to M₁/M₂ partner on S, fixed outside S)
      let p₁ : W → W := fun v =>
        if hv : v ∈ S then Classical.choose (hpartners v hv).1 else v
      let p₂ : W → W := fun v =>
        if hv : v ∈ S then Classical.choose (hpartners v hv).2 else v
      have hp₁_mem : ∀ v ∈ S, p₁ v ∈ S := fun v hv => by
        dsimp only [p₁]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).1).1
      have hp₁_adj : ∀ v ∈ S, M₁.Adj v (p₁ v) := fun v hv => by
        dsimp only [p₁]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).1).2
      have hp₂_mem : ∀ v ∈ S, p₂ v ∈ S := fun v hv => by
        dsimp only [p₂]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).2).1
      have hp₂_adj : ∀ v ∈ S, M₂.Adj v (p₂ v) := fun v hv => by
        dsimp only [p₂]; rw [dif_pos hv]; exact (Classical.choose_spec (hpartners v hv).2).2
      have hp₁_eq : ∀ u ∈ S, ∀ v ∈ S, M₁.Adj u v → p₁ u = v := fun u hu v _ huv =>
        hM₁ u (p₁ u) v (hp₁_adj u hu) huv
      have hp₂_eq : ∀ u ∈ S, ∀ v ∈ S, M₂.Adj u v → p₂ u = v := fun u hu v _ huv =>
        hM₂ u (p₂ u) v (hp₂_adj u hu) huv
      have hp₁_inv : ∀ v, p₁ (p₁ v) = v := fun v => by
        by_cases hv : v ∈ S
        · exact hp₁_eq (p₁ v) (hp₁_mem v hv) v hv (hp₁_adj v hv).symm
        · simp [p₁, hv]
      have hp₂_inv : ∀ v, p₂ (p₂ v) = v := fun v => by
        by_cases hv : v ∈ S
        · exact hp₂_eq (p₂ v) (hp₂_mem v hv) v hv (hp₂_adj v hv).symm
        · simp [p₂, hv]
      -- Work inside the subtype S so p₁, p₂ have no fixed points
      let q₁ : S → S := fun x => ⟨p₁ x.1, hp₁_mem x.1 x.2⟩
      let q₂ : S → S := fun x => ⟨p₂ x.1, hp₂_mem x.1 x.2⟩
      have hq₁_inv : ∀ x : S, q₁ (q₁ x) = x := fun x => Subtype.ext (hp₁_inv x.1)
      have hq₂_inv : ∀ x : S, q₂ (q₂ x) = x := fun x => Subtype.ext (hp₂_inv x.1)
      have hq₁_ne : ∀ x : S, q₁ x ≠ x := fun x h =>
        (hp₁_adj x.1 x.2).ne.symm (congrArg Subtype.val h)
      have hq₂_ne : ∀ x : S, q₂ x ≠ x := fun x h =>
        (hp₂_adj x.1 x.2).ne.symm (congrArg Subtype.val h)
      obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let x₀ : S := ⟨v₀, hv₀⟩
      let b : ℕ → S := Nat.rec x₀ (fun k x => if Even k then q₁ x else q₂ x)
      have hb_even : ∀ k, Even k → b (k + 1) = q₁ (b k) := fun k hk => by
        change (if Even k then q₁ (b k) else q₂ (b k)) = q₁ (b k)
        rw [if_pos hk]
      have hb_odd : ∀ k, ¬ Even k → b (k + 1) = q₂ (b k) := fun k hk => by
        change (if Even k then q₁ (b k) else q₂ (b k)) = q₂ (b k)
        rw [if_neg hk]
      have hne_odd : ∀ t i : ℕ, b i ≠ b (i + 2 * t + 1) :=
        altWalk_ne_odd q₁ q₂ hq₁_inv hq₂_inv hq₁_ne hq₂_ne x₀
      -- Pigeonhole on even indices gives an even period 2 * L with 1 ≤ L ≤ S.card
      have hex_coll : ∃ i j : Fin (S.card + 1), i ≠ j ∧ b (2 * i.val) = b (2 * j.val) := by
        apply Fintype.exists_ne_map_eq_of_card_lt (f := fun i : Fin (S.card + 1) => b (2 * i.val))
        simp [Fintype.card_coe]
      obtain ⟨i₀, j₀, hij_ne, hbij⟩ := hex_coll
      have hstep2_inj : Function.Injective (fun x : S => q₂ (q₁ x)) := fun x y h => by
        have h1 : q₁ x = q₁ y := by
          have := congrArg q₂ h; simpa [hq₂_inv] using this
        have := congrArg q₁ h1; simpa [hq₁_inv] using this
      have hb_two : ∀ k : ℕ, b (2 * (k + 1)) = q₂ (q₁ (b (2 * k))) := fun k => by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          hb_odd (2 * k + 1) (by rw [Nat.even_add_one]; simp),
          hb_even (2 * k) (even_two_mul k)]
      have hshift : ∀ a d : ℕ, b (2 * a) = b (2 * (a + d)) → b 0 = b (2 * d) := by
        intro a d
        induction a with
        | zero => intro h; simpa using h
        | succ a ih =>
          intro h
          rw [show a + 1 + d = (a + d) + 1 by omega, hb_two, hb_two] at h
          exact ih (hstep2_inj h)
      have hper : ∃ L : ℕ, 1 ≤ L ∧ b (2 * L) = b 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
        · refine ⟨j₀.val - i₀.val, by omega, ?_⟩
          have hEq : b (2 * i₀.val) = b (2 * (i₀.val + (j₀.val - i₀.val))) := by
            rw [show i₀.val + (j₀.val - i₀.val) = j₀.val by omega]; exact hbij
          exact (hshift i₀.val (j₀.val - i₀.val) hEq).symm
        · refine ⟨i₀.val - j₀.val, by omega, ?_⟩
          have hEq : b (2 * j₀.val) = b (2 * (j₀.val + (i₀.val - j₀.val))) := by
            rw [show j₀.val + (i₀.val - j₀.val) = i₀.val by omega]; exact hbij.symm
          exact (hshift j₀.val (i₀.val - j₀.val) hEq).symm
      obtain ⟨L, hL1, hperL⟩ := hper
      let Aeven : Finset W := (Finset.range L).image (fun k => (b (2 * k)).1)
      let Aodd : Finset W := (Finset.range L).image (fun k => (b (2 * k + 1)).1)
      let C : Finset W := Aeven ∪ Aodd
      have hC_sub : C ⊆ S := by
        intro u hu
        rcases Finset.mem_union.mp hu with h | h
        · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact (b (2 * k)).2
        · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact (b (2 * k + 1)).2
      have hdisj : Disjoint Aeven Aodd := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu1 with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hu2 with ⟨k₂, _, hEq⟩
        have hEqS : b (2 * k₁) = b (2 * k₂ + 1) := Subtype.ext hEq.symm
        rcases le_or_gt k₁ k₂ with hle | hgt
        · exact hne_odd (k₂ - k₁) (2 * k₁) (by
            rw [show 2 * k₁ + 2 * (k₂ - k₁) + 1 = 2 * k₂ + 1 by omega]; exact hEqS)
        · exact hne_odd (k₁ - k₂ - 1) (2 * k₂ + 1) (by
            rw [show 2 * k₂ + 1 + 2 * (k₁ - k₂ - 1) + 1 = 2 * k₁ by omega]; exact hEqS.symm)
      have hv₀_C : v₀ ∈ C := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
      -- Closedness of C under p₁ and p₂, swapping Aeven ↔ Aodd
      have hp₁_even : ∀ u ∈ Aeven, p₁ u ∈ Aodd := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
        exact congrArg Subtype.val (hb_even (2 * k) (even_two_mul k))
      have hp₁_odd : ∀ u ∈ Aodd, p₁ u ∈ Aeven := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
        have h := congrArg q₁ (hb_even (2 * k) (even_two_mul k))
        rw [hq₁_inv] at h
        exact (congrArg Subtype.val h).symm
      have hp₂_odd : ∀ u ∈ Aodd, p₂ u ∈ Aeven := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        have hkL : k < L := Finset.mem_range.mp hk
        have hstep : p₂ (b (2 * k + 1)).1 = (b (2 * (k + 1))).1 := by
          have h := hb_odd (2 * k + 1) (by rw [Nat.even_add_one]; simp)
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
          exact (congrArg Subtype.val h).symm
        rw [hstep]
        by_cases hk' : k + 1 < L
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk', rfl⟩
        · have heqL : k + 1 = L := by omega
          rw [heqL, hperL]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      have hp₂_even : ∀ u ∈ Aeven, p₂ u ∈ Aodd := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        have hkL : k < L := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0
          refine Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have h := hb_odd (2 * (L - 1) + 1) (by rw [Nat.even_add_one]; simp)
          rw [show 2 * (L - 1) + 1 + 1 = 2 * L by omega, hperL] at h
          have h2 := congrArg q₂ h
          rw [hq₂_inv] at h2
          exact (congrArg Subtype.val h2).symm
        · refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have h := hb_odd (2 * (k - 1) + 1) (by rw [Nat.even_add_one]; simp)
          rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega] at h
          have h2 := congrArg q₂ h
          rw [hq₂_inv] at h2
          exact (congrArg Subtype.val h2).symm
      -- Induct on S \ C
      have hSC_lt : (S \ C).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun hEq => ?_⟩
        have hv₀_in : v₀ ∈ S \ C := hEq.symm ▸ hv₀
        exact (Finset.mem_sdiff.mp hv₀_in).2 hv₀_C
      obtain ⟨f_rest, hfr₁, hfr₂⟩ := ih (S \ C).card hSC_lt (S \ C) rfl
      let f : W → Bool := fun u =>
        if u ∈ Aeven then false else if u ∈ Aodd then true else f_rest u
      refine ⟨f, ?_, ?_⟩
      · intro u hu v hv huv
        have hpv : p₁ u = v := hp₁_eq u hu v hv huv
        have hpu : p₁ v = u := hp₁_eq v hv u hu huv.symm
        by_cases huE : u ∈ Aeven
        · have hvO : v ∈ Aodd := hpv ▸ hp₁_even u huE
          have hvNotE : v ∉ Aeven := Finset.disjoint_right.mp hdisj hvO
          simp [f, huE, hvNotE, hvO]
        · by_cases huO : u ∈ Aodd
          · have hvE : v ∈ Aeven := hpv ▸ hp₁_odd u huO
            simp [f, huE, huO, hvE]
          · have hvNotE : v ∉ Aeven := fun h => huO (hpu ▸ hp₁_even v h)
            have hvNotO : v ∉ Aodd := fun h => huE (hpu ▸ hp₁_odd v h)
            have huSC : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨hu, by simp [C, huE, huO]⟩
            have hvSC : v ∈ S \ C := Finset.mem_sdiff.mpr ⟨hv, by simp [C, hvNotE, hvNotO]⟩
            simp only [f, if_neg huE, if_neg huO, if_neg hvNotE, if_neg hvNotO]
            exact hfr₁ u huSC v hvSC huv
      · intro u hu v hv huv
        have hpv : p₂ u = v := hp₂_eq u hu v hv huv
        have hpu : p₂ v = u := hp₂_eq v hv u hu huv.symm
        by_cases huE : u ∈ Aeven
        · have hvO : v ∈ Aodd := hpv ▸ hp₂_even u huE
          have hvNotE : v ∉ Aeven := Finset.disjoint_right.mp hdisj hvO
          simp [f, huE, hvNotE, hvO]
        · by_cases huO : u ∈ Aodd
          · have hvE : v ∈ Aeven := hpv ▸ hp₂_odd u huO
            simp [f, huE, huO, hvE]
          · have hvNotE : v ∉ Aeven := fun h => huO (hpu ▸ hp₂_even v h)
            have hvNotO : v ∉ Aodd := fun h => huE (hpu ▸ hp₂_odd v h)
            have huSC : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨hu, by simp [C, huE, huO]⟩
            have hvSC : v ∈ S \ C := Finset.mem_sdiff.mpr ⟨hv, by simp [C, hvNotE, hvNotO]⟩
            simp only [f, if_neg huE, if_neg huO, if_neg hvNotE, if_neg hvNotO]
            exact hfr₂ u huSC v hvSC huv

end DoubledGraphOpposition

theorem OMA.solution : OMA.R_arxiv_2208_08809_R1_H2_R1.H1 := by
  intro W inst dec L R pin safe hL hR ready
  obtain ⟨p, lp, rp⟩ := DoubledGraphOpposition.union_matchings_two_colorable_on L R hL hR
    (Fintype.card W) Finset.univ rfl
  let flipBit := (pin.map p).getD false
  let f := fun x => if flipBit then !(p x) else p x
  have preserve (x y : W) (hne : p x ≠ p y) : f x ≠ f y := by
    by_cases h : flipBit = true
    · simp only [f, h, if_true]
      intro eq
      apply hne
      cases hx : p x <;> cases hy : p y <;> simp [hx, hy] at eq ⊢
    · simpa only [f, if_neg h] using hne
  have hl : ∀ x y, L.Adj x y → f x ≠ f y :=
    fun x y h => preserve x y (lp x (Finset.mem_univ _) y (Finset.mem_univ _) h)
  have hr : ∀ x y, R.Adj x y → f x ≠ f y :=
    fun x y h => preserve x y (rp x (Finset.mem_univ _) y (Finset.mem_univ _) h)
  have hp : ∀ e, pin = some e → f e = false := by
    intro e he
    subst pin
    cases hx : p e <;> simp [f, flipBit, hx]
  choose g hg using ready f hl hr hp
  exact ⟨f, g, fun e => hg e g rfl⟩
