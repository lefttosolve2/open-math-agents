import OMAStatements.S_oeis_a329455

open OMA.S_oeis_a329455

private theorem avoidance_residue (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    ∃ m r : ℕ, 0 < m ∧ r.Coprime m ∧
      ∀ b ∈ s, ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ r + b ≡ a [MOD p] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by decide, by decide, by simp⟩
  | @insert b s hb ih =>
    have hne : b ≠ a := by
      intro he
      exact ha (he ▸ Finset.mem_insert_self b s)
    obtain ⟨m, r, hm, hr, hs⟩ := ih (fun h => ha (Finset.mem_insert_of_mem h))
    obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (m + a + b + 1)
    have hmp : m.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact fun h => (not_le_of_gt (by omega : m < p)) (Nat.le_of_dvd hm h)
    let t := a + p - b
    have ht : t + b ≡ a [MOD p] := by
      rw [show t + b = a + p by dsimp [t]; omega]
      simp [Nat.ModEq]
    have htp : t.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hz := (Nat.modEq_zero_iff_dvd.2 hd).add_right b
      have he := hz.symm.trans ht
      exact hne (by simpa only [zero_add, Nat.ModEq, Nat.mod_eq_of_lt (by omega : b < p),
        Nat.mod_eq_of_lt (by omega : a < p)] using he)
    let w := Nat.chineseRemainder hmp r t
    have hwm : w.val.Coprime m := w.prop.1.gcd_eq.trans hr
    have hwp : w.val.Coprime p := w.prop.2.gcd_eq.trans htp
    refine ⟨m * p, w.val, mul_pos hm hp.pos, Nat.coprime_mul_iff_right.2 ⟨hwm, hwp⟩, ?_⟩
    intro c hc
    rcases Finset.mem_insert.1 hc with hcb | hc
    · subst c
      exact ⟨p, hp, dvd_mul_left _ _, (w.prop.2.add_right b).trans ht⟩
    · obtain ⟨q, hq, hqm, hrc⟩ := hs c hc
      exact ⟨q, hq, hqm.trans (dvd_mul_right _ _),
        ((w.prop.1.of_dvd hqm).add_right c).trans hrc⟩

private theorem one_prime_sum (a B : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    ∃ x > B, (x + a).Prime ∧ ∀ b ∈ s, ¬ (x + b).Prime := by
  obtain ⟨m, r, hm, hr, hs⟩ := avoidance_residue a s ha
  obtain ⟨q, hq, hqp, hqr⟩ := Nat.forall_exists_prime_gt_and_modEq (B + a + m) hm.ne' hr
  let x := q - a
  have hxa : x + a = q := Nat.sub_add_cancel (by omega)
  refine ⟨x, by dsimp [x]; omega, hxa ▸ hqp, ?_⟩
  intro b hb hprime
  obtain ⟨p, hp, hpm, hrb⟩ := hs b hb
  have heq : (x + b) + a ≡ 0 + a [MOD p] := by
    rw [add_right_comm x b a, hxa, zero_add]
    exact ((hqr.of_dvd hpm).add_right b).trans hrb
  have hdvd := Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' a heq)
  have hpm' := Nat.le_of_dvd hm hpm
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
  · exact hp.ne_one h
  · dsimp [x] at h
    omega

private def good {n : ℕ} (f : Fin n → ℕ) : Prop :=
  StrictMono f ∧ ∀ i j : Fin n, i < j →
    ((f i + f j).Prime ↔ (j : ℕ) = (i : ℕ) + 2)

private theorem extend (n : ℕ) (f : Fin (n + 2) → ℕ) (hf : good f) :
    ∃ g : Fin (n + 1 + 2) → ℕ, good g ∧
      ∀ i : Fin (n + 2), g i.castSucc = f i := by
  classical
  let target : Fin (n + 2) := ⟨n, by omega⟩
  let forbidden := (Finset.univ.erase target).image f
  have hforbidden : f target ∉ forbidden := by
    intro h
    obtain ⟨i, hi, hif⟩ := Finset.mem_image.1 h
    exact (Finset.mem_erase.1 hi).1 (hf.1.injective hif)
  let bound := Finset.univ.sup f
  obtain ⟨x, hx, hxp, hcomposite⟩ := one_prime_sum (f target) bound forbidden hforbidden
  have hfx (i : Fin (n + 2)) : f i < x :=
    (Finset.le_sup (f := f) (Finset.mem_univ i)).trans_lt hx
  let g (i : Fin (n + 1 + 2)) :=
    if h : (i : ℕ) < n + 2 then f ⟨i, h⟩ else x
  refine ⟨g, ⟨?_, ?_⟩, fun i => dif_pos i.isLt⟩
  · intro i j hij
    have hi : (i : ℕ) < n + 2 := by
      have hj := j.isLt
      exact Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)
    by_cases hj : (j : ℕ) < n + 2
    · simpa only [g, dif_pos hi, dif_pos hj] using
        hf.1 (show (⟨i, hi⟩ : Fin (n + 2)) < ⟨j, hj⟩ from hij)
    · simpa only [g, dif_pos hi, dif_neg hj] using hfx ⟨i, hi⟩
  · intro i j hij
    have hi : (i : ℕ) < n + 2 := by
      have hj := j.isLt
      exact Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)
    by_cases hj : (j : ℕ) < n + 2
    · simpa only [g, dif_pos hi, dif_pos hj] using
        hf.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
    · simp only [g, dif_pos hi, dif_neg hj]
      have hjval : (j : ℕ) = n + 2 := by have := j.isLt; omega
      by_cases hit : (i : ℕ) = n
      · have hei : (⟨i, hi⟩ : Fin (n + 2)) = target := Fin.ext hit
        rw [hei, add_comm]
        exact iff_of_true hxp (by omega)
      · have himem : f ⟨i, hi⟩ ∈ forbidden :=
          Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_erase.2
            ⟨fun he => hit (congrArg Fin.val he), Finset.mem_univ _⟩, rfl⟩
        rw [add_comm]
        exact iff_of_false (hcomposite _ himem) (by omega)

private noncomputable def growing : (n : ℕ) → { f : Fin (n + 2) → ℕ // good f }
  | 0 => ⟨Fin.val, by
      refine ⟨fun _ _ h => h, ?_⟩
      intro i j hij
      have hlt : i.val < j.val := hij
      have hi : i.val = 0 := by have := i.isLt; have := j.isLt; omega
      have hj : j.val = 1 := by have := j.isLt; omega
      rw [hi, hj]
      decide⟩
  | n + 1 =>
    let h := extend n (growing n).val (growing n).prop
    ⟨h.choose, h.choose_spec.1⟩

private theorem growing_prefix (n : ℕ) (i : Fin (n + 2)) :
    (growing (n + 1)).val i.castSucc = (growing n).val i :=
  (extend n (growing n).val (growing n).prop).choose_spec.2 i

private noncomputable def raw (i : ℕ) : ℕ := (growing i).val ⟨i, by omega⟩

private theorem growing_value (n i : ℕ) (hi : i ≤ n) :
    (growing n).val ⟨i, by omega⟩ = raw i := by
  induction n with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hin : i ≤ n
    · exact (growing_prefix n ⟨i, by omega⟩).trans (ih hin)
    · have he : i = n + 1 := by omega
      subst i
      rfl

private theorem raw_valid : valid raw := by
  constructor
  · apply StrictMono.injective
    intro i j hij
    rw [← growing_value j i hij.le, ← growing_value j j le_rfl]
    exact (growing j).prop.1 (show (⟨i, by omega⟩ : Fin (j + 2)) < ⟨j, by omega⟩ from hij)
  · intro n
    have heq : primePairs raw n = Finset.univ.filter
        (fun p : Fin 5 × Fin 5 => (p.2 : ℕ) = (p.1 : ℕ) + 2) := by
      ext ⟨i, j⟩
      simp only [primePairs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hij, hp⟩
        have hle : n + i.val ≤ n + j.val := by have : i.val < j.val := hij; omega
        rw [← growing_value (n + j.val) (n + i.val) hle,
          ← growing_value (n + j.val) (n + j.val) le_rfl] at hp
        have hs := ((growing (n + j.val)).prop.2 ⟨n + i.val, by omega⟩
          ⟨n + j.val, by omega⟩ (show n + i.val < n + j.val by
            have : i.val < j.val := hij
            omega)).1 hp
        change n + j.val = n + i.val + 2 at hs
        omega
      · intro hs
        have hij : i < j := by change i.val < j.val; omega
        refine ⟨hij, ?_⟩
        have hlt : n + i.val < n + j.val := by omega
        rw [← growing_value (n + j.val) (n + i.val) hlt.le,
          ← growing_value (n + j.val) (n + j.val) le_rfl]
        exact ((growing (n + j.val)).prop.2 ⟨n + i.val, by omega⟩
          ⟨n + j.val, by omega⟩ hlt).2 (by change n + j.val = n + i.val + 2; omega)
    rw [heq]
    decide

private def agrees (f g : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, f i = g i

private def possible (f : ℕ → ℕ) (n k : ℕ) : Prop :=
  ∃ g, valid g ∧ agrees g f n ∧ g n = k

private theorem possible_exists (f : { f : ℕ → ℕ // valid f }) (n : ℕ) :
    ∃ k, possible f.val n k :=
  ⟨f.val n, f.val, f.prop, fun _ _ => rfl, rfl⟩

private noncomputable def lexStep (f : { f : ℕ → ℕ // valid f }) (n : ℕ) :
    { f : ℕ → ℕ // valid f } := by
  classical
  let h := Nat.find_spec (possible_exists f n)
  exact ⟨h.choose, h.choose_spec.1⟩

private theorem lexStep_prefix (f : { f : ℕ → ℕ // valid f }) (n : ℕ) :
    agrees (lexStep f n).val f.val n := by
  classical
  exact (Nat.find_spec (possible_exists f n)).choose_spec.2.1

private theorem lexStep_le (f : { f : ℕ → ℕ // valid f }) (n : ℕ) (g : ℕ → ℕ)
    (hg : valid g) (hagree : agrees g f.val n) : (lexStep f n).val n ≤ g n := by
  classical
  exact (Nat.find_spec (possible_exists f n)).choose_spec.2.2.trans_le
    (Nat.find_min' (possible_exists f n) ⟨g, hg, hagree, rfl⟩)

private noncomputable def lexStage : ℕ → { f : ℕ → ℕ // valid f }
  | 0 => ⟨raw, raw_valid⟩
  | n + 1 => lexStep (lexStage n) n

private noncomputable def lexLimit (i : ℕ) : ℕ := (lexStage (i + 1)).val i

private theorem lexLimit_prefix (n : ℕ) : agrees lexLimit (lexStage n).val n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases h : i < n
    · exact (ih i h).trans ((lexStep_prefix (lexStage n) n i h).symm)
    · have he : i = n := by omega
      subst i
      rfl

private theorem lexLimit_valid : valid lexLimit := by
  constructor
  · intro i j hij
    let n := max i j + 1
    have hi : i < n := Nat.lt_succ_of_le (le_max_left _ _)
    have hj : j < n := Nat.lt_succ_of_le (le_max_right _ _)
    rw [lexLimit_prefix n i hi, lexLimit_prefix n j hj] at hij
    exact (lexStage n).prop.1 hij
  · intro n
    have heq : primePairs lexLimit n = primePairs (lexStage (n + 5)).val n := by
      ext ⟨i,j⟩
      have hi : n + i.val < n + 5 := by have := i.isLt; omega
      have hj : n + j.val < n + 5 := by have := j.isLt; omega
      simp only [primePairs, Finset.mem_filter, lexLimit_prefix (n + 5) _ hi,
        lexLimit_prefix (n + 5) _ hj]
    rw [heq]
    exact (lexStage (n + 5)).prop.2 n

theorem OMA.solution : type_of% @OMA.S_oeis_a329455.main := by
  classical
  refine ⟨lexLimit, lexLimit_valid, ?_⟩
  intro b hb
  by_cases he : lexLimit = b
  · exact Or.inl he
  have hne : ∃ i, lexLimit i ≠ b i := by
    by_contra! h
    exact he (funext h)
  let i := Nat.find hne
  have hfirst : agrees lexLimit b i := by
    intro j hj
    by_contra h
    exact hj.not_ge (Nat.find_min' hne h)
  refine Or.inr ⟨i, hfirst, lt_of_le_of_ne ?_ (Nat.find_spec hne)⟩
  exact lexStep_le (lexStage i) i b hb (fun j hj =>
    (hfirst j hj).symm.trans (lexLimit_prefix i j hj))
