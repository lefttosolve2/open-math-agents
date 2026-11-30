import FormalConjectures.ErdosProblems.«772»

/-! A mixed-radix additive grid gives the upper bound for the largest guaranteed Sidon subset. -/
-- Credit: @Genbox

section
open Filter AdditiveCombinatorics

private def radix (a b : ℕ) : ℕ := 2 * (a + b) ^ 2 + 2 * (a + b) + 1
private def encode {a b : ℕ} (p : Fin a × Fin b) : ℕ :=
  p.1.val ^ 2 + radix a b * (p.1.val + radix a b * (p.2.val ^ 2 + radix a b * p.2.val))

private theorem recover {a b : ℕ} {p q u v : Fin a × Fin b}
    (he : encode p + encode q = encode u + encode v) :
    ((p.1 = u.1 ∧ q.1 = v.1) ∨ (p.1 = v.1 ∧ q.1 = u.1)) ∧
    ((p.2 = u.2 ∧ q.2 = v.2) ∨ (p.2 = v.2 ∧ q.2 = u.2)) := by
  let B := radix a b
  have splt {l r s t : ℕ} (hl : l < B) (hr : r < B) (h : l + B * s = r + B * t) : l = r ∧ s = t := by
    have heq : l = r := by simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using congrArg (· % B) h
    exact ⟨heq, Nat.mul_left_cancel (by omega) (Nat.add_left_cancel (heq ▸ h))⟩
  have spair {i j k l : ℕ} (hs : i + j = k + l) (hq : i ^ 2 + j ^ 2 = k ^ 2 + l ^ 2) :
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    have hp : i * j = k * l := by nlinarith [congrArg (· ^ 2) hs]
    have hsz : (i : ℤ) + j = k + l := by exact_mod_cast hs
    have hpz : (i : ℤ) * j = k * l := by exact_mod_cast hp
    have hz : ((i : ℤ) - k) * ((i : ℤ) - l) = 0 := by linear_combination (i : ℤ) * hsz - hpz
    rcases mul_eq_zero.mp hz with h | h
    · exact .inl ⟨by exact_mod_cast sub_eq_zero.mp h, by omega⟩
    · exact .inr ⟨by exact_mod_cast sub_eq_zero.mp h, by omega⟩
  have hlin {c d : ℕ} (hc : c ≤ a + b) (hd : d ≤ a + b) : c + d < B := by dsimp [B, radix]; nlinarith
  have hsq {c d : ℕ} (hc : c ≤ a + b) (hd : d ≤ a + b) : c ^ 2 + d ^ 2 < B := by
    have := Nat.pow_le_pow_left hc 2; have := Nat.pow_le_pow_left hd 2; dsimp [B, radix]; omega
  have hb (f : Fin a) : f.val ≤ a + b := by have := f.isLt; omega
  have hc (f : Fin b) : f.val ≤ a + b := by have := f.isLt; omega
  have h' : p.1.val ^ 2 + q.1.val ^ 2 + B * (p.1.val + q.1.val + B * (p.2.val ^ 2 + q.2.val ^ 2 + B * (p.2.val + q.2.val))) =
      u.1.val ^ 2 + v.1.val ^ 2 + B * (u.1.val + v.1.val + B * (u.2.val ^ 2 + v.2.val ^ 2 + B * (u.2.val + v.2.val))) := by
    convert he using 1 <;> unfold encode <;> dsimp only [B] <;> ring
  obtain ⟨rSq, h'⟩ := splt (hsq (hb p.1) (hb q.1)) (hsq (hb u.1) (hb v.1)) h'
  obtain ⟨rSum, h'⟩ := splt (hlin (hb p.1) (hb q.1)) (hlin (hb u.1) (hb v.1)) h'
  obtain ⟨cSq, cSum⟩ := splt (hsq (hc p.2) (hc q.2)) (hsq (hc u.2) (hc v.2)) h'
  simp only [Fin.ext_iff]; exact ⟨spair rSum rSq, spair cSum cSq⟩

private theorem encode_inj (a b : ℕ) : Function.Injective (encode : Fin a × Fin b → ℕ) := fun p q he => by
  obtain ⟨hi, hj⟩ := recover (p := p) (q := p) (u := q) (v := q) (by rw [he])
  exact Prod.ext (hi.elim And.left And.left) (hj.elim And.left And.left)

theorem OMA.solution : type_of% @Erdos772.erdos_772.variants.upper_bound := by
  classical
  refine ⟨8, fun k hk => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ); let a : ℕ := ⌈x⌉₊
  have hnx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx₁ : 1 ≤ x := Real.one_le_rpow hnx (by norm_num)
  have ha₁ : x ≤ a := Nat.le_ceil x
  have ha : 0 < a := Nat.ceil_pos.mpr (by linarith)
  have ha₂ : (a : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hsize : n ≤ a ^ 3 := by
    have hcube : x ^ 3 = n := by dsimp [x]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
    have h : x ^ 3 ≤ (a : ℝ) ^ 3 := by gcongr
    rw [hcube] at h; exact_mod_cast h
  have hH : Erdos772.H k n ≤ 2 * a ^ 2 := by
    let A : Finset ℕ := Finset.univ.image (encode : Fin a × Fin (a ^ 2) → ℕ)
    have hAc : n ≤ A.card := by
      rw [Finset.card_image_of_injective _ (encode_inj a (a ^ 2))]
      simpa [pow_succ, Nat.mul_comm] using hsize
    obtain ⟨A', hA', hA'card⟩ := Finset.exists_subset_card_eq hAc
    have hRep (m : ℕ) : sumRep (A' : Set ℕ) m ≤ k := by
      have hmon : sumRep (A' : Set ℕ) m ≤ sumRep (A : Set ℕ) m := by
        rw [sumRep_def, sumRep_def]
        exact Finset.card_le_card fun p hp => by
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
          exact ⟨hp.1, hA' hp.2.1, hA' hp.2.2⟩
      refine hmon.trans ((?_: sumRep (A : Set ℕ) m ≤ 4).trans hk)
      rw [sumRep_def]
      set R := (Finset.HasAntidiagonal.antidiagonal m).filter fun p => p.1 ∈ (A : Set ℕ) ∧ p.2 ∈ (A : Set ℕ)
      by_cases hne : R.Nonempty
      · obtain ⟨w, hw⟩ := hne
        simp only [R, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hw
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hw.2.1; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hw.2.2
        let rows : Finset (Fin a) := {u.1, v.1}; let cols : Finset (Fin (a ^ 2)) := {u.2, v.2}
        have hr : rows.card ≤ 2 := by simpa [rows] using Finset.card_insert_le u.1 ({v.1} : Finset (Fin a))
        have hc : cols.card ≤ 2 := by simpa [cols] using Finset.card_insert_le u.2 ({v.2} : Finset (Fin (a ^ 2)))
        refine (Finset.card_le_card_of_injOn Prod.fst (t := (rows ×ˢ cols).image (encode : Fin a × Fin (a ^ 2) → ℕ))
          (fun z hz => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hz
            obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hz.2.1; obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hz.2.2
            obtain ⟨hrows, hcols⟩ := recover (p := p) (q := q) (u := u) (v := v) (by rw [hp, hq, hu, hv, hw.1, hz.1])
            exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨by simpa [rows] using hrows.imp And.left And.left,
              by simpa [cols] using hcols.imp And.left And.left⟩, hp⟩)
          (fun x hx y hy he => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
            exact Prod.ext he (by omega))).trans (Finset.card_image_le.trans <| by rw [Finset.card_product]; exact Nat.mul_le_mul hr hc)
      · convert (show R.card ≤ 4 by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; decide)
    let bounds : Set ℕ := {r | r ≤ n ∧ ∀ X : Finset ℕ, X.card = n → (∀ m, sumRep X m ≤ k) →
      ∃ S ⊆ X, IsSidon (S : Set ℕ) ∧ r ≤ S.card}
    change sSup bounds ≤ _
    by_cases hne : bounds.Nonempty
    · refine csSup_le hne fun r ⟨_, hr⟩ => ?_
      obtain ⟨S, hS, hsid, hle⟩ := hr A' hA'card hRep
      have hSA : S ⊆ A := hS.trans hA'
      let T : Finset (Fin a × Fin (a ^ 2)) := Finset.univ.filter fun p => encode p ∈ S
      have hST : T.image encode = S := by
        ext m; constructor
        · rintro hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact (Finset.mem_filter.mp hp).2
        · intro hm; obtain ⟨p, _, he⟩ := Finset.mem_image.mp (hSA hm)
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hm⟩, he⟩
      let pick (j : Fin (a ^ 2)) : Fin a := if h : ∃ i : Fin a, (i, j) ∈ T then h.choose else ⟨0, ha⟩
      have hpick {p : Fin a × Fin (a ^ 2)} (hp : p ∈ T) : (pick p.2, p.2) ∈ T := by
        have h : ∃ i : Fin a, (i, p.2) ∈ T := ⟨p.1, hp⟩; simpa [pick, dif_pos h] using h.choose_spec
      let f (p : Fin a × Fin (a ^ 2)) : Fin (a ^ 2) ⊕ (Fin a × Fin a) :=
        if p.1 = pick p.2 then .inl p.2 else .inr (pick p.2, p.1)
      have hf : Set.InjOn f (↑T : Set (Fin a × Fin (a ^ 2))) := fun p hp q hq he => by
        change p ∈ T at hp; change q ∈ T at hq
        by_cases hpr : p.1 = pick p.2 <;> by_cases hqr : q.1 = pick q.2
        · have hcol : p.2 = q.2 := Sum.inl.inj (by simpa only [f, if_pos hpr, if_pos hqr] using he)
          exact Prod.ext (hpr.trans ((congrArg pick hcol).trans hqr.symm)) hcol
        · simp [f, hpr, hqr] at he
        · simp [f, hpr, hqr] at he
        · have hrows := Sum.inr.inj (by simpa only [f, if_neg hpr, if_neg hqr] using he)
          have hr : pick p.2 = pick q.2 := congrArg Prod.fst hrows
          have hrow : p.1 = q.1 := congrArg Prod.snd hrows
          let p' : Fin a × Fin (a ^ 2) := (pick p.2, p.2); let q' : Fin a × Fin (a ^ 2) := (pick q.2, q.2)
          have hrect : encode p + encode q' = encode q + encode p' := by unfold encode; dsimp [p', q']; rw [hr, hrow]; ring
          have hinj := encode_inj a (a ^ 2)
          rcases hsid (encode p) (Finset.mem_filter.mp hp).2 (encode q) (Finset.mem_filter.mp hq).2
            (encode q') (Finset.mem_filter.mp (hpick hq)).2 (encode p') (Finset.mem_filter.mp (hpick hp)).2 hrect with h | h
          · exact hinj h.1
          · exact (hpr (congrArg Prod.fst (hinj h.1))).elim
      have hcard : S.card ≤ a ^ 2 + a ^ 2 := by
        rw [← hST, Finset.card_image_of_injective _ (encode_inj a (a ^ 2))]
        simpa [pow_two] using Finset.card_le_card_of_injOn (t := Finset.univ) f (fun _ _ => Finset.mem_univ _) hf
      exact hle.trans (by omega)
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hsq : x ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [x]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
  calc (Erdos772.H k n : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by exact_mod_cast hH
    _ ≤ 2 * (2 * x) ^ 2 := by gcongr
    _ = 8 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← hsq]; ring

end
