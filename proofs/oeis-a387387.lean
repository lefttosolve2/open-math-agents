import OMAStatements.S_oeis_a387387

open OMA.S_oeis_a387387

private theorem admissibleOfSmallCard {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hcard : s.card < p) : ∃ a : ℕ, ∀ h ∈ s, ¬ p ∣ a + h := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let bad : Finset (ZMod p) := s.image (fun h : ℕ => -(h : ZMod p))
  have hlt : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact Finset.card_image_le.trans_lt hcard
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x.val, fun h hh hd => hx (Finset.mem_image.mpr ⟨h, hh, ?_⟩)⟩
  have he := (ZMod.natCast_eq_zero_iff (x.val + h) p).mpr hd
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at he
  exact (eq_neg_of_add_eq_zero_left he).symm

private theorem extendAvoiding (s : Finset ℕ) (B d : ℕ) (hz : 0 ∈ s)
    (hs : admissible s) (hdB : d ≤ B) (hd : d ∉ s) :
    ∃ t : Finset ℕ, ∃ q : ℕ,
      s ⊆ t ∧ admissible t ∧ (∀ h ∈ t, h ≤ B → h ∈ s) ∧
      (∀ a : ℕ, q < a → (∀ h ∈ t, (a + h).Prime) → ¬ (a + d).Prime) := by
  classical
  obtain ⟨q, hql, hq⟩ := Nat.exists_infinite_primes (max B (s.sup id) + 1)
  have hqB : B < q := by omega
  have hqs : ∀ h ∈ s, h < q := fun h hh =>
    lt_of_le_of_lt (Finset.le_sup (f := id) hh) (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  let W := (q - 1).factorial
  have hW : (W : ZMod q) ≠ 0 := by
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff W q).mp he
    have hle : q ≤ q - 1 := hq.dvd_factorial.mp hdiv
    have := hq.pos
    omega
  let residues := (Finset.univ : Finset (ZMod q)).erase d
  let lift : ZMod q → ℕ := fun r =>
    if r.val ∈ s then r.val else W * ((r / (W : ZMod q)).val + q)
  let t := residues.image lift
  have hlift (r : ZMod q) : (lift r : ZMod q) = r := by
    unfold lift
    split_ifs
    · exact ZMod.natCast_zmod_val r
    · push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, mul_comm,
        div_mul_cancel₀ _ hW]
  have hlarge (r : ZMod q) (hr : r.val ∉ s) : B < lift r := by
    rw [show lift r = W * ((r / (W : ZMod q)).val + q) by simp [lift, hr]]
    have hw := Nat.factorial_pos (q - 1)
    have hh := Nat.mul_le_mul_right ((r / (W : ZMod q)).val + q) (show 1 ≤ W by exact hw)
    simp only [one_mul] at hh
    omega
  have hst : s ⊆ t := by
    intro h hh
    have hv : ((h : ZMod q)).val = h := ZMod.val_natCast_of_lt (hqs h hh)
    refine Finset.mem_image.mpr ⟨h, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro he
      have hvd : ((d : ZMod q)).val = d := ZMod.val_natCast_of_lt (hdB.trans_lt hqB)
      exact hd (by rwa [← hvd, ← he, hv])
    · simp [lift, hv, hh]
  refine ⟨t, q, hst, ?_, ?_, ?_⟩
  · intro p hp
    rcases lt_trichotomy p q with hpq | heq | hqp
    · obtain ⟨a, ha⟩ := hs p hp
      refine ⟨a, ?_⟩
      intro h hh hdvd
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hh
      by_cases hr : r.val ∈ s
      · exact ha _ hr (by simpa [lift, hr] using hdvd)
      · have hw : p ∣ W := Nat.dvd_factorial hp.pos (by omega)
        have hl : p ∣ lift r := by
          simp only [lift, if_neg hr]
          exact dvd_mul_of_dvd_left hw _
        exact ha 0 hz (by simpa using (Nat.dvd_add_iff_left hl).2 hdvd)
    · subst p
      let x := (-(d : ZMod q)).val
      refine ⟨x, ?_⟩
      intro h hh hdiv
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hh
      have he := (ZMod.natCast_eq_zero_iff (x + lift r) q).mpr hdiv
      rw [Nat.cast_add, show (x : ZMod q) = -(d : ZMod q) by exact ZMod.natCast_zmod_val _,
        hlift r] at he
      exact (Finset.mem_erase.mp hr).1 (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using he))
    · apply admissibleOfSmallCard hp
      have hc : residues.card ≤ q := by
        simpa [ZMod.card] using Finset.card_le_card
          (Finset.subset_univ (s := residues))
      exact Finset.card_image_le.trans_lt (hc.trans_lt hqp)
  · intro h hh hb
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hh
    by_cases hr : r.val ∈ s
    · simpa [lift, hr] using hr
    · exact (not_lt_of_ge hb (hlarge r hr)).elim
  · intro a haq hap hpd
    let r : ZMod q := -(a : ZMod q)
    by_cases hr : r = (d : ZMod q)
    · have he : (a : ZMod q) + (d : ZMod q) = 0 := by rw [← hr]; simp [r]
      have hdiv := (ZMod.natCast_eq_zero_iff (a + d) q).mp (by rw [Nat.cast_add]; exact he)
      exact (hpd.eq_one_or_self_of_dvd q hdiv).elim hq.ne_one (by omega)
    · have hmem : lift r ∈ t := Finset.mem_image.mpr
        ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩
      have hp := hap _ hmem
      have he : ((a + lift r : ℕ) : ZMod q) = 0 := by rw [Nat.cast_add, hlift r]; simp [r]
      have hdiv := (ZMod.natCast_eq_zero_iff (a + lift r) q).mp he
      exact (hp.eq_one_or_self_of_dvd q hdiv).elim hq.ne_one (by omega)

private theorem extendAll (f : Finset ℕ) (B : ℕ) :
    ∀ s : Finset ℕ, 0 ∈ s → admissible s → (∀ d ∈ f, d ≤ B ∧ d ∉ s) →
    ∃ t : Finset ℕ, ∃ Q : ℕ, s ⊆ t ∧ admissible t ∧
      (∀ a : ℕ, Q < a → (∀ h ∈ t, (a + h).Prime) → ∀ d ∈ f, ¬ (a + d).Prime) := by
  classical
  induction f using Finset.induction_on with
  | empty => exact fun s _ hs _ => ⟨s, 0, subset_rfl, hs, by simp⟩
  | insert d f _ ih =>
    intro s hz hs h
    obtain ⟨hB, hd⟩ := h d (Finset.mem_insert_self _ _)
    obtain ⟨v, q, hsv, hv, hsmall, hex⟩ := extendAvoiding s B d hz hs hB hd
    have hnext (k : ℕ) (hk : k ∈ f) : k ≤ B ∧ k ∉ v := by
      obtain ⟨hb, hn⟩ := h k (Finset.mem_insert_of_mem hk)
      exact ⟨hb, fun hm => hn (hsmall k hm hb)⟩
    obtain ⟨t, Q, hvt, ht, havoid⟩ := ih v (hsv hz) hv hnext
    refine ⟨t, max q Q, hsv.trans hvt, ht, ?_⟩
    intro a ha hp k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hex a ((le_max_left _ _).trans_lt ha) (fun j hj => hp j (hvt hj))
    · exact havoid a ((le_max_right _ _).trans_lt ha) hp k hk

theorem OMA.solution : type_of% @OMA.S_oeis_a387387.main := by
  classical
  intro hl s hz hs
  let B := s.sup id
  let f := Finset.range (B + 1) \ s
  obtain ⟨t, Q, hst, ht, havoid⟩ := extendAll f B s hz hs (by
    intro d hd
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hd
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h₁), h₂⟩)
  obtain ⟨a, ha, hp⟩ := hl t ht Q
  refine ⟨a, fun d hd => ⟨?_, fun hm => hp d (hst hm)⟩⟩
  intro hdprime
  by_contra hn
  exact havoid a ha hp d (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩) hdprime
