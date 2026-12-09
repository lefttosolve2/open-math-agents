/-
Constructive proof for MathOverflow #97580.
-/

import OMAStatements.S_mo_97580

open OMA.S_mo_97580

private theorem graded_rep_true :
    ∀ (a : Nat) (bs : List Bool) (h : Int),
      0 ≤ h → IsGradedInterval bs (h + (a : Int)) →
      IsGradedInterval (List.replicate a true ++ bs) h
  | 0, bs, h, _, hbs => by simpa using hbs
  | a + 1, bs, h, hh, hbs => by
    rw [List.replicate_succ, List.cons_append, IsGradedInterval]
    refine ⟨hh, graded_rep_true a bs (h + 1) (by omega) ?_⟩
    have heq : (h + 1) + (a : Int) = h + ((a + 1 : Nat) : Int) := by omega
    rw [heq]; exact hbs

private theorem graded_rep_false :
    ∀ (b : Nat) (bs : List Bool) (h : Int),
      (b : Int) ≤ h → IsGradedInterval bs (h - (b : Int)) →
      IsGradedInterval (List.replicate b false ++ bs) h
  | 0, bs, h, _, hbs => by simpa using hbs
  | b + 1, bs, h, hb, hbs => by
    rw [List.replicate_succ, List.cons_append, IsGradedInterval]
    refine ⟨by omega, graded_rep_false b bs (h - 1) (by omega) ?_⟩
    have heq : (h - 1) - (b : Int) = h - ((b + 1 : Nat) : Int) := by omega
    rw [heq]; exact hbs

private theorem valid_le :
    ∀ {prev : Nat} {mid : List (Nat × Nat)} {last : Nat},
      ValidDoubleSeqAux prev mid last → ∀ pv ∈ mid, pv.2 ≤ pv.1
  | _, [], _, _, _, h => nomatch h
  | _, (p, v) :: rest, _, hval, pv, hmem => by
    rcases hval with ⟨_, h2, hrest⟩
    cases List.mem_cons.mp hmem with
    | inl heq => rw [heq]; exact Nat.le_of_lt h2
    | inr htail => exact valid_le hrest pv htail

private theorem foldl_dim_valid :
    ∀ (mid : List (Nat × Nat)) (prev last : Nat),
      (∀ pv ∈ mid, pv.2 ≤ pv.1) →
      mid.foldl (fun acc pv => acc + pv.1 - pv.2) prev + last =
        prev + (mid.foldl (fun acc pv => acc + pv.1 - pv.2) 0 + last)
  | [], prev, last, _ => by simp
  | pv :: rest, prev, last, hmid => by
    dsimp only [List.foldl]
    have hpv : pv.2 ≤ pv.1 := hmid pv (List.Mem.head _)
    have hrest : ∀ q ∈ rest, q.2 ≤ q.1 := fun q hq => hmid q (List.Mem.tail _ hq)
    have ih1 := foldl_dim_valid rest (prev + pv.1 - pv.2) last hrest
    have ih2 := foldl_dim_valid rest (0 + pv.1 - pv.2) last hrest
    omega

private theorem expand_valid_and_len :
    ∀ (mid : List (Nat × Nat)) (prev last : Nat),
      ValidDoubleSeqAux prev mid last →
      IsGradedInterval (expandDoubleSeqAux prev mid last) (prev : Int) ∧
      (expandDoubleSeqAux prev mid last).length + prev =
        2 * (mid.foldl (fun acc pv => acc + pv.1 - pv.2) 0 + last) := by
  intro mid
  induction mid with
  | nil =>
    intro prev last hlt
    have hlt' : prev < last := hlt
    dsimp only [expandDoubleSeqAux, List.foldl]
    refine ⟨?_, ?_⟩
    · refine graded_rep_true (last - prev) (List.replicate last false) (prev : Int) (by omega) ?_
      have heq : (prev : Int) + ((last - prev : Nat) : Int) = (last : Int) := by omega
      rw [heq]
      simpa using graded_rep_false last [] (last : Int) (by omega) (by show (last : Int) - (last : Int) = 0; omega)
    · rw [List.length_append, List.length_replicate, List.length_replicate]
      have hsub : last - prev + prev = last := Nat.sub_add_cancel (Nat.le_of_lt hlt')
      omega
  | cons pv rest ih =>
    intro prev last hval
    rcases hval with ⟨h1, h2, hrest⟩
    have ih_res := ih pv.2 last hrest
    dsimp only [expandDoubleSeqAux, List.foldl]
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc]
      refine graded_rep_true (pv.1 - prev) _ (prev : Int) (by omega) ?_
      have heq1 : (prev : Int) + ((pv.1 - prev : Nat) : Int) = (pv.1 : Int) := by omega
      rw [heq1]
      refine graded_rep_false (pv.1 - pv.2) _ (pv.1 : Int) (by omega) ?_
      have heq2 : (pv.1 : Int) - ((pv.1 - pv.2 : Nat) : Int) = (pv.2 : Int) := by omega
      rw [heq2]; exact ih_res.1
    · rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate]
      have hmid : ∀ q ∈ rest, q.2 ≤ q.1 := valid_le hrest
      have hfold := foldl_dim_valid rest (0 + pv.1 - pv.2) last hmid
      have hlen := ih_res.2
      have hs1 : pv.1 - prev + prev = pv.1 := Nat.sub_add_cancel (Nat.le_of_lt h1)
      have hs2 : pv.1 - pv.2 + pv.2 = pv.1 := Nat.sub_add_cancel (Nat.le_of_lt h2)
      omega

private theorem doubleSeq_thm (s : RawDoubleSeq) (hs : ValidDoubleSeq s) :
    IsGradedInterval (expandDoubleSeq s) 0 ∧
    (expandDoubleSeq s).length = 2 * doubleSeqDim s := by
  have h := expand_valid_and_len s.mid 0 s.lastPeak hs
  simpa [expandDoubleSeq, doubleSeqDim] using h

private theorem simplex_valid : ∀ n : Nat, IsGradedInterval (simplexSteps n) 0
  | 0 => rfl
  | n + 1 => ⟨by omega, by omega, simplex_valid n⟩

private theorem simplex_len : ∀ n : Nat, (simplexSteps n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [simplexSteps, simplex_len n]; omega

private theorem simplexFace_ext {n : Nat} {f g : SimplexFace n} (h : f.map = g.map) : f = g := by
  cases f; cases g; dsimp only at h; cases h; rfl

private theorem simplexFace_ge {n : Nat} (f : SimplexFace n) :
    ∀ (i : Nat) (hi : i < n), i ≤ (f.map ⟨i, hi⟩).val
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have ih := simplexFace_ge f i (Nat.lt_of_succ_lt hi)
    have hlt := f.strictMono ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (by show i < i + 1; omega)
    have : (f.map ⟨i, Nat.lt_of_succ_lt hi⟩).val < (f.map ⟨i + 1, hi⟩).val := hlt
    omega

private theorem simplexFace_le {n : Nat} (f : SimplexFace n) :
    ∀ (k : Nat) (hk : k < n), (f.map ⟨n - 1 - k, by omega⟩).val ≤ n - k
  | 0, hk => by have := (f.map ⟨n - 1 - 0, by omega⟩).isLt; omega
  | k + 1, hk => by
    have ih := simplexFace_le f k (Nat.lt_of_succ_lt hk)
    have hlt := f.strictMono ⟨n - 1 - (k + 1), by omega⟩ ⟨n - 1 - k, by omega⟩ (by show n - 1 - (k + 1) < n - 1 - k; omega)
    have : (f.map ⟨n - 1 - (k + 1), by omega⟩).val < (f.map ⟨n - 1 - k, by omega⟩).val := hlt
    omega

private theorem simplexFace_mono_step {n : Nat} (f : SimplexFace n) (i : Fin n) (hi : i.val + 1 < n) :
    (f.map i).val + 1 ≤ (f.map ⟨i.val + 1, hi⟩).val :=
  f.strictMono i ⟨i.val + 1, hi⟩ (by show i.val < i.val + 1; omega)

private def faceOf {n : Nat} (k : Fin (n + 1)) : SimplexFace n where
  map i := if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  strictMono i j hij := by
    have : i.val < j.val := hij
    simp only [Fin.lt_def]
    split <;> split <;> dsimp only <;> omega

private def missAux {n : Nat} (f : SimplexFace n) : Nat → Nat
  | 0 => n
  | m + 1 =>
    let idx := n - (m + 1)
    if h : idx < n then
      if (f.map ⟨idx, h⟩).val = idx then missAux f m else idx
    else n

private theorem missAux_le {n : Nat} (f : SimplexFace n) :
    ∀ m : Nat, m ≤ n → missAux f m ≤ n
  | 0, _ => Nat.le_refl n
  | m + 1, hm => by
    dsimp only [missAux]
    split
    · split
      · exact missAux_le f m (Nat.le_of_succ_le hm)
      · omega
    · exact Nat.le_refl n

private theorem missAux_spec {n : Nat} (f : SimplexFace n) :
    ∀ (m : Nat), m ≤ n →
      (∀ i : Fin n, i.val < n - m → (f.map i).val = i.val) →
      let k := missAux f m
      (∀ i : Fin n, i.val < k → (f.map i).val = i.val) ∧
      (∀ i : Fin n, k ≤ i.val → (f.map i).val = i.val + 1)
  | 0, _hm, hpref => by
    dsimp only [missAux]
    refine ⟨fun i _ => hpref i (by have := i.isLt; omega), fun i hi => by have := i.isLt; omega⟩
  | m + 1, hm, hpref => by
    dsimp only [missAux]
    have hidx : n - (m + 1) < n := by omega
    rw [dif_pos hidx]
    by_cases heq : (f.map ⟨n - (m + 1), hidx⟩).val = n - (m + 1)
    · rw [if_pos heq]
      apply missAux_spec f m (Nat.le_of_succ_le hm)
      intro i hi
      by_cases hlt : i.val < n - (m + 1)
      · exact hpref i hlt
      · have hieq : i = ⟨n - (m + 1), hidx⟩ := Fin.ext (by show i.val = n - (m + 1); omega)
        rw [hieq]; exact heq
    · rw [if_neg heq]
      refine ⟨fun i hi => hpref i (by omega), fun i hi => ?_⟩
      have hge : n - (m + 1) + 1 ≤ (f.map ⟨n - (m + 1), hidx⟩).val := by
        have := simplexFace_ge f (n - (m + 1)) hidx; omega
      have hstep : ∀ d : Nat, (hd : n - (m + 1) + d < n) →
          n - (m + 1) + d + 1 ≤ (f.map ⟨n - (m + 1) + d, hd⟩).val := by
        intro d
        induction d with
        | zero => intro _; exact hge
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          have h2 := simplexFace_mono_step f ⟨n - (m + 1) + d, by omega⟩ hd
          dsimp only at h2
          have heq_idx : (⟨n - (m + 1) + (d + 1), hd⟩ : Fin n) =
              ⟨n - (m + 1) + d + 1, by omega⟩ := Fin.ext (Nat.add_assoc _ _ _).symm
          rw [heq_idx]
          omega
      have hlo := hstep (i.val - (n - (m + 1))) (by omega)
      have hieq : (⟨n - (m + 1) + (i.val - (n - (m + 1))), by omega⟩ : Fin n) = i :=
        Fin.ext (by show n - (m + 1) + (i.val - (n - (m + 1))) = i.val; omega)
      rw [hieq] at hlo
      have hhi := simplexFace_le f (n - 1 - i.val) (by have := i.isLt; omega)
      have hieq2 : (⟨n - 1 - (n - 1 - i.val), by have := i.isLt; omega⟩ : Fin n) = i :=
        Fin.ext (by show n - 1 - (n - 1 - i.val) = i.val; have := i.isLt; omega)
      rw [hieq2] at hhi
      omega

private theorem simplexFace_equiv (n : Nat) : Nonempty (SimplexFace n ≃ Fin (n + 1)) := by
  refine ⟨{
    toFun := fun f => ⟨missAux f n, Nat.lt_succ_of_le (missAux_le f n (Nat.le_refl n))⟩
    invFun := faceOf
    left_inv := fun f => by
      have hs := missAux_spec f n (Nat.le_refl n) (fun i hi => by omega)
      apply simplexFace_ext
      funext i
      dsimp only [faceOf]
      by_cases hlt : i.val < missAux f n
      · rw [if_pos hlt]; exact Fin.ext (hs.1 i hlt).symm
      · rw [if_neg hlt]; exact Fin.ext (hs.2 i (Nat.le_of_not_lt hlt)).symm
    right_inv := fun k => by
      apply Fin.ext
      dsimp only
      have hs := missAux_spec (faceOf k) n (Nat.le_refl n) (fun i hi => by omega)
      by_cases hlt : missAux (faceOf k) n < k.val
      · have hlt_n : missAux (faceOf k) n < n := by have := k.isLt; omega
        have h1 := hs.2 ⟨missAux (faceOf k) n, hlt_n⟩ (Nat.le_refl _)
        have h2 : ((faceOf k).map ⟨missAux (faceOf k) n, hlt_n⟩).val = missAux (faceOf k) n :=
          congrArg Fin.val (if_pos hlt)
        dsimp only at h1
        omega
      · by_cases hgt : k.val < missAux (faceOf k) n
        · have hlt_n : k.val < n := by
            have := missAux_le (faceOf k) n (Nat.le_refl n); omega
          have h1 := hs.1 ⟨k.val, hlt_n⟩ hgt
          have h2 : ((faceOf k).map ⟨k.val, hlt_n⟩).val = k.val + 1 :=
            congrArg Fin.val (if_neg (Nat.lt_irrefl _))
          dsimp only at h1
          omega
        · omega
  }⟩

private theorem dropAt_len : ∀ (k : Nat) (bs : List Bool), k < bs.length → (dropAt k bs).length + 1 = bs.length
  | _, [], hk => by simp at hk
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: xs, hk => by
    dsimp only [dropAt, List.length]
    have := dropAt_len k xs (by simp at hk; omega)
    omega

private theorem peak_reduce_aux :
    ∀ (k : Nat) (bs : List Bool) (h : Int),
      k + 3 < bs.length →
      bs[k]? = some true → bs[k + 1]? = some true →
      bs[k + 2]? = some false → bs[k + 3]? = some false →
      IsGradedInterval bs h →
      IsGradedInterval (dropAt (k + 1) (dropAt (k + 2) bs)) h
  | 0, b0 :: b1 :: b2 :: b3 :: rest, h, _, hb0, hb1, hb2, hb3, hvalid => by
    simp at hb0 hb1 hb2 hb3; subst hb0 hb1 hb2 hb3
    dsimp only [dropAt, IsGradedInterval] at *
    rcases hvalid with ⟨h0, h1, h2, h3, hrest⟩
    have heq : h + 1 + 1 - 1 - 1 = h + 1 - 1 := by omega
    rw [heq] at hrest
    exact ⟨h0, by omega, hrest⟩
  | k + 1, b :: bs, h, hk, hb0, hb1, hb2, hb3, hvalid => by
    dsimp only [dropAt]
    have hk' : k + 3 < bs.length := by simp at hk; omega
    cases b
    · rcases hvalid with ⟨hh, hrest⟩
      exact ⟨hh, peak_reduce_aux k bs (h - 1) hk' hb0 hb1 hb2 hb3 hrest⟩
    · rcases hvalid with ⟨hh, hrest⟩
      exact ⟨hh, peak_reduce_aux k bs (h + 1) hk' hb0 hb1 hb2 hb3 hrest⟩

private theorem peak_reduce (n : Nat) (g : GradedInterval (n + 1)) (k : Nat)
    (hk : k + 3 < g.steps.length)
    (h0 : g.steps[k]? = some true) (h1 : g.steps[k + 1]? = some true)
    (h2 : g.steps[k + 2]? = some false) (h3 : g.steps[k + 3]? = some false) :
    IsGradedInterval (dropAt (k + 1) (dropAt (k + 2) g.steps)) 0 ∧
    (dropAt (k + 1) (dropAt (k + 2) g.steps)).length = 2 * n := by
  refine ⟨peak_reduce_aux k g.steps 0 hk h0 h1 h2 h3 g.valid, ?_⟩
  have l1 := dropAt_len (k + 2) g.steps (by omega)
  have l2 := dropAt_len (k + 1) (dropAt (k + 2) g.steps) (by omega)
  have lg := g.len_eq
  omega

theorem OMA.solution : type_of% @OMA.S_mo_97580.main :=
  ⟨doubleSeq_thm,
   fun n => ⟨simplex_valid n, simplex_len n, simplexFace_equiv n⟩,
   peak_reduce,
   ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩, by decide,
    ⟨Nat.zero_lt_two, Nat.zero_lt_two, Nat.zero_lt_two⟩, by decide, by decide, by decide⟩⟩
