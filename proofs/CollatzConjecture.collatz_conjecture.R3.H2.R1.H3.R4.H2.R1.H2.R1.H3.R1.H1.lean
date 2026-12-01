import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1_H3_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.H3.R1.H1
-- (Mazur Two-Stage Unweighted Terminal Mass & Offset-Domination Theorem)
-- Credit: @Twalways

/-!
# Proof of Two-Stage Unweighted Terminal Mass & Offset-Domination Theorem

1. **Exact offset upper bound (`Maps/OffsetBound`)**: for every positive-entry word `v`,
   `2^|v| * off(v) + 2^|v| * 2^(v.sum) ≤ 3^|v| * 2^(v.sum)`, whence `2 * 3^|v| ≤ 2^|v| * R`
   forces `2 * off(v) < 2^(v.sum) * R`.
2. **Pure weight-band ⇒ source window (`Terminal/SourceWindow`)**: for `m = (2^(v.sum)*R - off(v))/3^|v|`,
   `3^|v| * 2^(j-(W-1)) ≤ 2^(v.sum) * R < 3^|v| * 2^j` together with `2 * off(v) < 2^(v.sum) * R`
   yields `2^(j - W) ≤ m < 2^j`.
3. **Exact affine concatenation (`Maps/ConcatAdmissible`)**:
   `off(v ++ h) = 3^|h| * off(v) + 2^(v.sum) * off(h)`, giving exact 3-adic divisibility and
   window bounds for `v ++ h` directly from `M`.
4. **Suffix-free disjointness & exact double-sum identity (`Terminal/UnweightedMass`)**:
   suffix-freeness of `H` makes `(h, v) ↦ v ++ h` globally injective, so
   `∑_{w ∈ F} ω(w) = ∑_{h ∈ H} ω(h) * ∑_{v ∈ V h} ω(v)`.
-/

open CollatzConjecture

private def affPair (w : List ℕ) : ℕ × ℕ :=
  w.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)

private def wordWeight (w : List ℕ) : ℚ :=
  ((3 ^ w.length : ℕ) : ℚ) / ((2 ^ w.sum : ℕ) : ℚ)

private lemma wordWeight_append (v h : List ℕ) :
    wordWeight (v ++ h) = wordWeight h * wordWeight v := by
  unfold wordWeight
  simp only [List.length_append, List.sum_append, pow_add, Nat.cast_mul]
  ring

private lemma affPair_fst (w : List ℕ) : (affPair w).1 = 3 ^ w.length := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    simp only [affPair, List.foldr_cons, List.length_cons, pow_succ']
    exact congrArg (3 * ·) ih

private lemma affPair_snd_cons (e : ℕ) (es : List ℕ) :
    (affPair (e :: es)).2 = 3 ^ es.length + 2 ^ e * (affPair es).2 := by
  simp only [affPair, List.foldr_cons]
  rw [show (es.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).1 = 3 ^ es.length
    from affPair_fst es]

private lemma affPair_append (v h : List ℕ) :
    (affPair (v ++ h)).2 = 3 ^ h.length * (affPair v).2 + 2 ^ v.sum * (affPair h).2 := by
  induction v with
  | nil =>
    simp [affPair]
  | cons e es ih =>
    simp only [List.cons_append, affPair_snd_cons, List.length_append, List.sum_cons, pow_add]
    rw [ih]
    ring

private lemma length_le_sum_of_pos (v : List ℕ) (hv : ∀ e ∈ v, 1 ≤ e) : v.length ≤ v.sum := by
  induction v with
  | nil => simp
  | cons e es ih =>
    have he : 1 ≤ e := hv e List.mem_cons_self
    have hes : ∀ a ∈ es, 1 ≤ a := fun a ha => hv a (List.mem_cons_of_mem e ha)
    have hih := ih hes
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma offset_bound (v : List ℕ) (hv : ∀ e ∈ v, 1 ≤ e) :
    2 ^ v.length * (affPair v).2 + 2 ^ v.length * 2 ^ v.sum ≤ 3 ^ v.length * 2 ^ v.sum := by
  induction v with
  | nil => simp [affPair]
  | cons e es ih =>
    have he : 1 ≤ e := hv e List.mem_cons_self
    have hes : ∀ a ∈ es, 1 ≤ a := fun a ha => hv a (List.mem_cons_of_mem e ha)
    have hih := ih hes
    have hlen : es.length ≤ es.sum := length_le_sum_of_pos es hes
    have hpow_le : 2 ^ (es.length + 1) ≤ 2 ^ (e + es.sum) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [affPair_snd_cons, List.length_cons, List.sum_cons]
    have h1 : 2 ^ (es.length + 1) * 3 ^ es.length ≤ 3 ^ es.length * 2 ^ (e + es.sum) := by
      rw [mul_comm (3 ^ es.length)]
      exact Nat.mul_le_mul_right _ hpow_le
    have h2 : 2 * 2 ^ e * (2 ^ es.length * (affPair es).2 + 2 ^ es.length * 2 ^ es.sum) ≤
        2 * 2 ^ e * (3 ^ es.length * 2 ^ es.sum) := Nat.mul_le_mul_left _ hih
    have hlhs : 2 ^ (es.length + 1) * (3 ^ es.length + 2 ^ e * (affPair es).2) +
        2 ^ (es.length + 1) * 2 ^ (e + es.sum) =
        2 ^ (es.length + 1) * 3 ^ es.length +
          2 * 2 ^ e * (2 ^ es.length * (affPair es).2 + 2 ^ es.length * 2 ^ es.sum) := by
      rw [pow_succ', pow_add]; ring
    have hrhs : 3 ^ (es.length + 1) * 2 ^ (e + es.sum) =
        3 ^ es.length * 2 ^ (e + es.sum) + 2 * 2 ^ e * (3 ^ es.length * 2 ^ es.sum) := by
      rw [pow_succ', pow_add]; ring
    rw [hlhs, hrhs]
    omega

private lemma two_mul_offset_lt_of_dom {v : List ℕ} {R : ℕ}
    (hv : ∀ e ∈ v, 1 ≤ e) (hdom : 2 * 3 ^ v.length ≤ 2 ^ v.length * R) :
    2 * (affPair v).2 < 2 ^ v.sum * R := by
  have hb := offset_bound v hv
  have hpos : 0 < 2 ^ v.length * 2 ^ v.sum := by positivity
  have hlt : 2 ^ v.length * (affPair v).2 < 3 ^ v.length * 2 ^ v.sum := by omega
  have hmul : 2 ^ v.length * (2 * (affPair v).2) < 2 ^ v.length * (2 ^ v.sum * R) := by
    calc 2 ^ v.length * (2 * (affPair v).2)
        = 2 * (2 ^ v.length * (affPair v).2) := by ring
      _ < 2 * (3 ^ v.length * 2 ^ v.sum) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ = (2 * 3 ^ v.length) * 2 ^ v.sum := by ring
      _ ≤ (2 ^ v.length * R) * 2 ^ v.sum := Nat.mul_le_mul_right _ hdom
      _ = 2 ^ v.length * (2 ^ v.sum * R) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro M j W c H V hW2 hWj hc hsf hHV hmass
  let F : Finset (List ℕ) := H.biUnion fun h => (V h).image (fun v => v ++ h)
  -- Pairwise disjointness of the images for distinct h1 ≠ h2 ∈ H (from suffix-freeness)
  have hdisj : Set.PairwiseDisjoint (H : Set (List ℕ))
      (fun h => (V h).image (fun v => v ++ h)) := by
    intro h1 hh1 h2 hh2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨v2, _, heq⟩ := Finset.mem_image.mp hw2
    rcases List.append_eq_append_iff.mp heq with ⟨a, _, ha⟩ | ⟨b, _, hb⟩
    · have hsuf : h1 <:+ h2 := ⟨a, ha.symm⟩
      exact hne (hsf h1 hh1 h2 hh2 hsuf)
    · have hsuf : h2 <:+ h1 := ⟨b, hb.symm⟩
      exact hne (hsf h2 hh2 h1 hh1 hsuf).symm
  refine ⟨F, ?_, ?_⟩
  · intro w hw
    obtain ⟨h, hh, hwimg⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hwimg
    obtain ⟨hh_pos, hh_le, hh_dvd, hVspec⟩ := hHV h hh
    obtain ⟨hv_pos, hv_dom, hv_lo, hv_hi, hv_dvd⟩ := hVspec v hv
    set R : ℕ := (2 ^ h.sum * M - (affPair h).2) / 3 ^ h.length with hR_def
    have hR_aff : 3 ^ h.length * R + (affPair h).2 = 2 ^ h.sum * M := by
      have hmul : 3 ^ h.length * R = 2 ^ h.sum * M - (affPair h).2 :=
        Nat.mul_div_cancel' hh_dvd
      change (affPair h).2 ≤ 2 ^ h.sum * M at hh_le
      omega
    have hv_off_lt : 2 * (affPair v).2 < 2 ^ v.sum * R := two_mul_offset_lt_of_dom hv_pos hv_dom
    set m : ℕ := (2 ^ v.sum * R - (affPair v).2) / 3 ^ v.length with hm_def
    have hm_aff : 3 ^ v.length * m + (affPair v).2 = 2 ^ v.sum * R := by
      have hmul : 3 ^ v.length * m = 2 ^ v.sum * R - (affPair v).2 :=
        Nat.mul_div_cancel' hv_dvd
      omega
    have hm_lo : 2 ^ (j - W) ≤ m := by
      have hpow_step : 2 ^ (j - (W - 1)) = 2 * 2 ^ (j - W) := by
        rw [show j - (W - 1) = (j - W) + 1 by omega, pow_succ']
      have h3m : 2 * (3 ^ v.length * 2 ^ (j - W)) < 2 * (3 ^ v.length * m) := by
        have h1 : 3 ^ v.length * (2 * 2 ^ (j - W)) ≤ 2 ^ v.sum * R := by
          rw [← hpow_step]; exact hv_lo
        linarith only [h1, hm_aff, hv_off_lt]
      have h3pos : 0 < 2 * 3 ^ v.length := by positivity
      have hle : 2 * 3 ^ v.length * 2 ^ (j - W) ≤ 2 * 3 ^ v.length * m := by linarith only [h3m]
      exact Nat.le_of_mul_le_mul_left hle h3pos
    have hm_hi : m < 2 ^ j := by
      have hv_hi' : 2 ^ v.sum * R < 3 ^ v.length * 2 ^ j := hv_hi
      have hlt : 3 ^ v.length * m < 3 ^ v.length * 2 ^ j := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hvh_aff : 3 ^ (v ++ h).length * m + (affPair (v ++ h)).2 = 2 ^ (v ++ h).sum * M := by
      rw [affPair_append, List.length_append, List.sum_append, pow_add, pow_add]
      calc 3 ^ v.length * 3 ^ h.length * m +
            (3 ^ h.length * (affPair v).2 + 2 ^ v.sum * (affPair h).2)
          = 3 ^ h.length * (3 ^ v.length * m + (affPair v).2) + 2 ^ v.sum * (affPair h).2 := by ring
        _ = 3 ^ h.length * (2 ^ v.sum * R) + 2 ^ v.sum * (affPair h).2 := by rw [hm_aff]
        _ = 2 ^ v.sum * (3 ^ h.length * R + (affPair h).2) := by ring
        _ = 2 ^ v.sum * (2 ^ h.sum * M) := by rw [hR_aff]
        _ = 2 ^ v.sum * 2 ^ h.sum * M := by ring
    refine ⟨fun e he => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.mp he with hev | heh
      · exact hv_pos e hev
      · exact hh_pos e heh
    · change 3 ^ (v ++ h).length * 2 ^ (j - W) + (affPair (v ++ h)).2 ≤ 2 ^ (v ++ h).sum * M
      have := Nat.mul_le_mul_left (3 ^ (v ++ h).length) hm_lo
      omega
    · change 2 ^ (v ++ h).sum * M < 3 ^ (v ++ h).length * 2 ^ j + (affPair (v ++ h)).2
      have := Nat.mul_lt_mul_of_pos_left hm_hi (by positivity : 0 < 3 ^ (v ++ h).length)
      omega
    · change 3 ^ (v ++ h).length ∣ (2 ^ (v ++ h).sum * M - (affPair (v ++ h)).2)
      refine ⟨m, ?_⟩
      omega
  · have hsum_eq :
        ∑ w ∈ F, wordWeight w =
        ∑ h ∈ H, wordWeight h * ∑ v ∈ V h, wordWeight v := by
      dsimp only [F]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hinj : Set.InjOn (fun v : List ℕ => v ++ h) (V h : Set (List ℕ)) :=
        fun _ _ _ _ heq => List.append_cancel_right heq
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact wordWeight_append v h
    simpa only [wordWeight] using (hsum_eq.symm ▸ hmass)
