import OMAStatements.S_oeis_a157261

-- A157261 is multiplicative. The exact catalogue claim is refuted below.
-- Credit: @loredan1994. Statement by @julianibarz, based on the OEIS entry.
-- Block and promotion structure follows van de Bult et al., A Slow-Growing
-- Sequence Defined by an Unusual Recurrence (2007), and van de Pol's
-- treatment of Gijswijt's sequence. See the submission for source links.

namespace OMA.S_oeis_a157261

private theorem scan_append_prefix (t : ℕ) (u v : List ℕ) (c : ℕ) :
    completedRunsAux t u c <+: completedRunsAux t (u ++ v) c := by
  induction u generalizing c with
  | nil => simp [completedRunsAux]
  | cons x xs ih =>
    by_cases e : x = t
    · simpa [completedRunsAux, e] using ih (c + 1)
    · by_cases h : c = 0
      · simpa [completedRunsAux, e, h] using ih 0
      · obtain ⟨w, hw⟩ := ih 0
        exact ⟨w, by simpa [completedRunsAux, e, h] using congrArg (List.cons c) hw⟩

private theorem scan_mono {u v : List ℕ} (h : u <+: v) (t : ℕ) :
    completedRuns t u <+: completedRuns t v := by
  obtain ⟨w, rfl⟩ := h
  exact scan_append_prefix t u w 0

private theorem word_succ (n : ℕ) : gijswijtPrefix n <+: gijswijtPrefix (n+1) := by
  cases n with
  | zero => simp [gijswijtPrefix, gijswijtPrefixRev]
  | succ n =>
    unfold gijswijtPrefix
    simp only [gijswijtPrefixRev, Function.iterate_succ_apply', gijswijtStep, List.reverse_cons]
    exact List.prefix_append ..

private theorem cluster_mono {m n : ℕ} (h : m ≤ n) :
    completedClusters m <+: completedClusters n := by
  apply scan_mono
  apply scan_mono
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k h ih => exact ih.trans (word_succ k)

theorem value_of_completed {i N : ℕ} (hN : i < (completedClusters N).length) :
    a157261 (i + 1) = (completedClusters N).getD i 0 := by
  classical
  have h : ∃ M, i + 1 ≤ (completedClusters M).length := ⟨N, hN⟩
  change (if h' : ∃ M, i + 1 ≤ (completedClusters M).length then
    (completedClusters (Nat.find h')).getD i 0 else 0) = _
  rw [dif_pos h]
  have before := cluster_mono (Nat.find_min' h hN)
  obtain ⟨w, hw⟩ := before
  have hi : i < (completedClusters (Nat.find h)).length := Nat.find_spec h
  rw [← hw]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi]

/-- A function of the exponent of 2 alone, with value one on odd arguments, is multiplicative. -/
theorem multiplicative_of_two_adic (f : ArithmeticFunction ℕ) (g : ℕ → ℕ)
    (hodd : g 0 = 1) (hf : ∀ n, n ≠ 0 → f n = g (n.factorization 2)) :
    f.IsMultiplicative := by
  refine ⟨by simpa [hodd] using hf 1 one_ne_zero, ?_⟩
  intro m n hc
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [hf (m*n) (mul_ne_zero hm hn), hf m hm, hf n hn, Nat.factorization_mul hm hn,
    Finsupp.add_apply]
  by_cases h : 2 ∣ m
  · have hn2 : ¬ 2 ∣ n := by
      intro hh
      have hdiv := Nat.dvd_gcd h hh
      rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hdiv
      omega
    simp [Nat.factorization_eq_zero_of_not_dvd hn2, hodd]
  · simp [Nat.factorization_eq_zero_of_not_dvd h, hodd]

theorem refute_of_cluster_certificates (g : ℕ → ℕ) (hodd : g 0 = 1)
    (cert : ∀ i : ℕ, ∃ N, i < (completedClusters N).length ∧
      (completedClusters N).getD i 0 = g ((i+1).factorization 2)) :
    ¬ (¬ a157261.IsMultiplicative) := by
  apply not_not_intro
  apply multiplicative_of_two_adic _ g hodd
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨N, hi, he⟩ := cert i
  exact (value_of_completed hi).trans he

/-- After a delimiter, a run scanner starts again with zero carry. -/
private theorem scan_delimited (t sep : ℕ) (h : sep ≠ t) (u v : List ℕ) (c : ℕ) :
    completedRunsAux t (u ++ sep :: v) c =
      completedRunsAux t (u ++ [sep]) c ++ completedRuns t v := by
  induction u generalizing c with
  | nil =>
    by_cases hc : c = 0 <;> simp [completedRunsAux, completedRuns, hc, h]
  | cons x xs ih =>
    by_cases hx : x = t
    · simp only [List.cons_append, completedRunsAux, hx, if_true]
      exact ih _
    · by_cases hc : c = 0 <;> simp [completedRunsAux, hx, hc, ih]

private theorem scan_add_one {w : List ℕ} (v : List ℕ) :
    completedRuns 2 ((w ++ [1]) ++ v) = completedRuns 2 (w ++ [1]) ++ completedRuns 2 v := by
  simpa [completedRuns, List.append_assoc] using scan_delimited 2 1 (by decide) w v 0

private theorem scan_add_singleton {w : List ℕ} (v : List ℕ) :
    completedRuns 3 ((w ++ [1]) ++ v) = completedRuns 3 (w ++ [1]) ++ completedRuns 3 v := by
  simpa [completedRuns, List.append_assoc] using scan_delimited 3 1 (by decide) w v 0

/-- The actual prefix ending at the first 1 of the next even-indexed chunk. -/
def wordThrough (T : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => [1, 1, 2, 1]
  | n+1 => wordThrough T n ++ ([1] ++ T ((n+1).factorization 2) ++ [1, 1, 2, 1])

private theorem wordThrough_end (T : ℕ → List ℕ) (n : ℕ) :
    ∃ u, wordThrough T n = u ++ [1] := by
  cases n with
  | zero => exact ⟨[1,1,2], rfl⟩
  | succ n =>
    refine ⟨wordThrough T n ++ ([1] ++ T ((n+1).factorization 2) ++ [1,1,2]), ?_⟩
    simp [wordThrough, List.append_assoc]

private theorem run_two_end (T : ℕ → List ℕ) (n : ℕ) :
    ∃ u, completedRuns 2 (wordThrough T n) = u ++ [1] := by
  obtain ⟨u, hu⟩ : ∃ u, wordThrough T n = (u ++ [1]) ++ [2,1] := by
    cases n with
    | zero => exact ⟨[1], rfl⟩
    | succ n =>
      refine ⟨wordThrough T n ++ ([1] ++ T ((n+1).factorization 2) ++ [1]), ?_⟩
      simp [wordThrough, List.append_assoc]
  exact ⟨completedRuns 2 (u ++ [1]), by rw [hu, scan_add_one]; rfl⟩

/-- A chunk with one or more triple runs and at most a final singleton.
The two flanking odd chunks contribute singleton runs. -/
def chunkRuns (T : List ℕ) := completedRuns 2 ([1] ++ T ++ [1,1,2,1])

private theorem replicate_scan (k c : ℕ) (s : List ℕ) :
    completedRunsAux 3 (List.replicate k 3 ++ s) c = completedRunsAux 3 s (c+k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    simpa [List.replicate_succ, completedRunsAux, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (c+1)

private theorem group_of_triples (k : ℕ) (hk : k ≠ 0) (tail : Bool) :
    completedRuns 3 (List.replicate k 3 ++ (if tail then [1,1] else [1])) = [k] := by
  unfold completedRuns
  rw [replicate_scan]
  cases tail <;> simp [completedRunsAux, hk]

private theorem scan_wordThrough (T : ℕ → List ℕ) (g : ℕ → ℕ)
    (hg : ∀ e, g e ≠ 0) (chunks : ∀ e, ∃ tail : Bool,
        chunkRuns (T e) = List.replicate (g e) 3 ++ (if tail then [1,1] else [1])) :
    ∀ n, completedRuns 3 (completedRuns 2 (wordThrough T n)) =
      (List.range n).map (fun i => g ((i+1).factorization 2)) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w, hw⟩ := wordThrough_end T n
    obtain ⟨v, hv⟩ := run_two_end T n
    obtain ⟨tail, ht⟩ := chunks ((n+1).factorization 2)
    rw [wordThrough, hw, scan_add_one, ← hw, hv, scan_add_singleton, ← hv, ih]
    change _ ++ completedRuns 3 (chunkRuns _) = _
    rw [ht, group_of_triples _ (hg _) tail]
    simp [List.range_succ]

/-- Given the word-level block description, the theorem is refuted for exactly the
    catalogue's scan and Nat.find indexing, including the first and zero entries. -/
theorem refute_of_glue_chunks (T : ℕ → List ℕ) (g : ℕ → ℕ)
    (hodd : g 0 = 1) (hg : ∀ e, g e ≠ 0)
    (chunks : ∀ e, ∃ tail : Bool,
        chunkRuns (T e) = List.replicate (g e) 3 ++ (if tail then [1,1] else [1]))
    (raw : ∀ n, ∃ N, gijswijtPrefix N = wordThrough T n) :
    ¬ (¬ a157261.IsMultiplicative) := by
  apply refute_of_cluster_certificates g hodd
  intro i
  obtain ⟨N, hN⟩ := raw (i+1)
  refine ⟨N, ?_, ?_⟩ <;> unfold completedClusters <;>
    rw [hN, scan_wordThrough T g hg chunks]
  · simp
  · simp [List.getD_eq_getElem?_getD]

/-- A finite word of complete triples of 2 separated from adjacent runs.
The natural index records the number of complete triples. -/
inductive CompleteTriples : ℕ → List ℕ → Prop where
  | nil : CompleteTriples 0 []
  | delimiter {k : ℕ} {s : List ℕ} (x : ℕ) (hx : x ≠ 2) :
      CompleteTriples k s → CompleteTriples k (x :: s)
  | triple {k : ℕ} {s : List ℕ} (x : ℕ) (hx : x ≠ 2) :
      CompleteTriples k s → CompleteTriples (k+1) (2 :: 2 :: 2 :: x :: s)

private theorem scan_complete {k : ℕ} {s : List ℕ} (h : CompleteTriples k s) (tail : List ℕ) :
    completedRunsAux 2 (s ++ tail) 0 = List.replicate k 3 ++ completedRunsAux 2 tail 0 := by
  induction h with
  | nil => rfl
  | delimiter x hx hs ih => simpa [completedRunsAux, hx] using ih
  | triple x hx hs ih => simpa [completedRunsAux, hx, List.replicate_succ] using congrArg (List.cons 3) ih

private theorem chunks_of_shape (t : List ℕ) (g : ℕ) (h : ∃ s : List ℕ, ∃ tail : Bool,
    CompleteTriples g s ∧ t = s ++ (if tail then [2] else [])) :
    ∃ tail : Bool, chunkRuns t = List.replicate g 3 ++ (if tail then [1,1] else [1]) := by
  obtain ⟨s, tail, hs, rfl⟩ := h
  refine ⟨tail, ?_⟩
  unfold chunkRuns completedRuns
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  simp only [completedRunsAux, show (1:ℕ) ≠ 2 by decide, if_false, if_pos]
  rw [scan_complete hs]
  cases tail <;> rfl

theorem refute_of_block_structure (T : ℕ → List ℕ) (g : ℕ → ℕ)
    (hodd : g 0 = 1) (hg : ∀ e, g e ≠ 0)
    (shape : ∀ e, ∃ s : List ℕ, ∃ tail : Bool,
        CompleteTriples (g e) s ∧ T e = s ++ (if tail then [2] else []))
    (raw : ∀ n, ∃ N, gijswijtPrefix N = wordThrough T n) :
    ¬ (¬ a157261.IsMultiplicative) :=
  refute_of_glue_chunks T g hodd hg (fun e => chunks_of_shape (T e) (g e) (shape e)) raw

/-- The binary ruler word before its largest and last symbol. -/
def rulerBefore : ℕ → List ℕ
  | 0 => []
  | j+1 => rulerBefore j ++ [j] ++ rulerBefore j

/-- A block constructed from the first Gijswijt glue strings as in van de Bult,
    Gijswijt, Linderman, Sloane and Wilks. Its zero index represents their B₂. -/
def gluedBlock (S : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => [1,1,2]
  | j+1 => gluedBlock S j ++ gluedBlock S j ++ S j

/-- The zero index represents the original authors' T₂. -/
def runningGlue (S : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => [2]
  | j+1 => runningGlue S j ++ S j

private def joinChunk (T : ℕ → List ℕ) (e : ℕ) : List ℕ := [1,1] ++ T e

/-- The chunk decomposition is exact for every finite block, including the last chunk. -/
theorem finite_word_from_glue (S : ℕ → List ℕ) (j : ℕ) :
    gluedBlock S j = (rulerBefore j ++ [j]).flatMap (joinChunk (runningGlue S)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [gluedBlock, ih, rulerBefore, List.flatMap_append, joinChunk, runningGlue, List.append_assoc]

private theorem valuation_shift {a j : ℕ} (ha : 0 < a) (haj : a < 2^j) :
    (2^j + a).factorization 2 = a.factorization 2 := by
  let e := a.factorization 2
  have he : e < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.ordProj_le 2 ha.ne').trans_lt haj)
  have hsum : 2^j + a ≠ 0 := by omega
  have low : 2^e ∣ a := Nat.ordProj_dvd a 2
  have high : ¬ 2^(e+1) ∣ a := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization ha.ne']
    dsimp [e]
    omega
  have hl : 2^e ∣ (2^j+a) := (Nat.dvd_add_iff_right (pow_dvd_pow 2 he.le)).mp low
  have hh : ¬ 2^(e+1) ∣ (2^j+a) := mt (Nat.dvd_add_iff_right (pow_dvd_pow 2 he)).mpr high
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hsum] at hl hh
  change _ = e
  omega

private def valIndex (i : ℕ) := (i+1).factorization 2

private theorem ruler_before_valuation (j : ℕ) :
    rulerBefore j = (List.range (2^j-1)).map valIndex := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let w : ℕ := 2^j
    have hw : 0 < w := pow_pos (by decide) _
    have wrec : w - 1 + 1 = w := by omega
    have hr : List.range (2^(j+1)-1) =
        (List.range (w-1) ++ [w-1]) ++ (List.range (w-1)).map (w+·) := by
      calc
        _ = List.range (w+(w-1)) := by congr 1; change 2^j.succ - 1 = _; rw [pow_succ]; dsimp [w] at *; omega
        _ = List.range w ++ (List.range (w-1)).map (w+·) := List.range_add
        _ = _ := by rw [← List.range_succ, Nat.succ_eq_add_one, wrec]
    have hmm : ((List.range (w-1)).map (w+·)).map valIndex =
        (List.range (w-1)).map valIndex := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      have ha' := List.mem_range.mp ha
      change (w+a+1).factorization 2 = (a+1).factorization 2
      rw [Nat.add_assoc]
      exact valuation_shift (by omega) (by change a+1 < w; omega)
    have last : valIndex (w-1) = j := by
      change (w-1+1).factorization 2 = _
      rw [wrec]
      exact Nat.factorization_pow_self Nat.prime_two
    rw [rulerBefore, ih, hr, List.map_append, List.map_append, hmm]
    simp [last, w]

theorem finite_word_from_valuation (S : ℕ → List ℕ) (j : ℕ) :
    gluedBlock S j = ((List.range (2^j)).map valIndex).flatMap (joinChunk (runningGlue S)) := by
  rw [finite_word_from_glue, ruler_before_valuation]
  have hp : 0 < (2:ℕ)^j := by positivity
  have h : (2:ℕ)^j - 1 + 1 = 2^j := by omega
  have hx : valIndex (2^j-1) = j := by
    change (2^j-1+1).factorization 2 = _
    rw [h]
    exact Nat.factorization_pow_self Nat.prime_two
  have hr := List.range_succ (n := (2:ℕ)^j-1)
  rw [Nat.succ_eq_add_one, h] at hr
  rw [hr]
  simp [hx]


private def expansion (S : ℕ → List ℕ) (k : ℕ) :=
    ((List.range k).map valIndex).flatMap (joinChunk (runningGlue S))

private theorem expansion_succ (S : ℕ → List ℕ) (k : ℕ) :
    expansion S (k+1) = expansion S k ++ joinChunk (runningGlue S) (valIndex k) := by
  simp [expansion, List.range_succ]

private theorem expansion_mono (S : ℕ → List ℕ) {k t : ℕ} (h : k ≤ t) :
    expansion S k <+: expansion S t := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ t h ih =>
    rw [expansion_succ]
    exact ih.trans (List.prefix_append ..)

private theorem through_eq_expansion (S : ℕ → List ℕ) (n : ℕ) :
    wordThrough (fun e => runningGlue S (e+1)) n = expansion S (2*n+1) ++ [1] := by
  induction n with
  | zero => simp [wordThrough, expansion, List.range_succ, valIndex, joinChunk, runningGlue]
  | succ n ih =>
    have h1 : valIndex (2*n+1) = (n+1).factorization 2 + 1 := by
      change (2*n+1+1).factorization 2 = _
      rw [show 2*n+1+1 = 2*(n+1) by omega, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply]
      simp [Nat.prime_two.factorization_self, Nat.add_comm]
    have h2 : valIndex (2*n+1+1) = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    rw [wordThrough, ih, show 2*n.succ+1 = (2*n+1+1)+1 by omega,
      expansion_succ S (2*n+1+1), expansion_succ S (2*n+1), h2, h1]
    simp [joinChunk, runningGlue, List.append_assoc]

private theorem wordThrough_subblock (S : ℕ → List ℕ) (n : ℕ) :
    wordThrough (fun e => runningGlue S (e+1)) n <+: gluedBlock S (2*n+2) := by
  have hstep : expansion S (2*n+1) ++ [1] <+: expansion S (2*n+1+1) := by
    rw [expansion_succ S (2*n+1)]
    exact ⟨[1] ++ runningGlue S (valIndex (2*n+1)), by simp [joinChunk, List.append_assoc]⟩
  rw [through_eq_expansion, finite_word_from_valuation]
  apply hstep.trans
  exact expansion_mono S (Nat.lt_pow_self (by decide : 1 < 2)).le

theorem refute_of_published_blocks (S : ℕ → List ℕ) (g : ℕ → ℕ)
    (hodd : g 0 = 1) (hg : ∀ e, g e ≠ 0)
    (shape : ∀ e, ∃ u : List ℕ, ∃ tail : Bool,
        CompleteTriples (g e) u ∧ runningGlue S (e+1) = u ++ (if tail then [2] else []))
    (blockPrefix : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N) :
    ¬ (¬ a157261.IsMultiplicative) := by
  apply refute_of_cluster_certificates g hodd
  intro i
  let T := fun e => runningGlue S (e+1)
  obtain ⟨N, h⟩ := blockPrefix (2*(i+1)+2)
  have hword := (wordThrough_subblock S (i+1)).trans h
  obtain ⟨w, hw⟩ := scan_mono (scan_mono hword 2) 3
  have hscan := scan_wordThrough T g hg (fun e => chunks_of_shape _ _ (shape e)) (i+1)
  change completedRuns 3 (completedRuns 2 (wordThrough T (i+1))) ++ w = completedClusters N at hw
  rw [hscan] at hw
  refine ⟨N, ?_, ?_⟩ <;> rw [← hw]
  · simp; omega
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append]


end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

/-- Concatenation power of a finite word. -/
def wordCopies (y : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => y ++ wordCopies y k

theorem le_countPrefixRepeats_iff (fuel k : ℕ) (y u : List ℕ) :
    k ≤ countPrefixRepeats fuel y u ↔ k ≤ fuel ∧ wordCopies y k <+: u := by
  induction fuel generalizing k u with
  | zero => cases k <;> simp [countPrefixRepeats, wordCopies]
  | succ f ih =>
    cases k with
    | zero => simp [wordCopies]
    | succ k =>
      by_cases h : y <+: u
      · obtain ⟨r, rfl⟩ := h
        simp [countPrefixRepeats, wordCopies, List.isPrefixOf_iff_prefix, Nat.add_comm 1, ih]
      · have no : ¬ y ++ wordCopies y k <+: u := fun p => h ((List.prefix_append ..).trans p)
        simp [countPrefixRepeats, List.isPrefixOf_iff_prefix, h, wordCopies, no]

private theorem fold_max_ge_iff (f : ℕ → ℕ) (ls : List ℕ) (acc k : ℕ) :
    k ≤ ls.foldl (fun m i => max m (f i)) acc ↔ k ≤ acc ∨ ∃ i ∈ ls, k ≤ f i := by
  induction ls generalizing acc with
  | nil => simp
  | cons i is ih => simp [List.foldl_cons, ih, or_assoc]

private theorem length_copies (y : List ℕ) (k : ℕ) :
    (wordCopies y k).length = k*y.length := by
  induction k with
  | zero => simp [wordCopies]
  | succ k ih => simp [wordCopies, ih, Nat.succ_mul, Nat.add_comm]

theorem le_curlingNumberRev_iff (u : List ℕ) {k : ℕ} (hk : 0 < k) :
    k ≤ curlingNumberRev u ↔ ∃ y : List ℕ, y ≠ [] ∧ wordCopies y k <+: u := by
  unfold curlingNumberRev
  rw [fold_max_ge_iff]
  constructor
  · rintro (zero | ⟨i, hi, h⟩)
    · omega
    · obtain ⟨ipos, ilt⟩ := List.mem_range'_1.mp hi
      refine ⟨u.take i, ?_, ((le_countPrefixRepeats_iff ..).mp h).2⟩
      apply List.length_pos_iff.mp
      rw [List.length_take]
      omega
  · rintro ⟨y, hy, hp⟩
    have ylen : 0 < y.length := List.length_pos_iff.mpr hy
    have yl : y <+: u := by
      cases k with
      | zero => omega
      | succ k => exact (List.prefix_append y (wordCopies y k)).trans hp
    have len := hp.length_le
    rw [length_copies] at len
    have klen : k ≤ u.length := le_trans (Nat.le_mul_of_pos_right k ylen) len
    right
    refine ⟨y.length, List.mem_range'_1.mpr ⟨ylen, by have := yl.length_le; omega⟩, ?_⟩
    obtain ⟨r, rfl⟩ := yl
    apply (le_countPrefixRepeats_iff ..).mpr
    exact ⟨klen, by simpa using hp⟩

private theorem copies_comm (y : List ℕ) (k : ℕ) :
    wordCopies y k ++ y = y ++ wordCopies y k := by
  induction k with
  | zero => simp [wordCopies]
  | succ k ih => simpa only [wordCopies, List.append_assoc] using congrArg (y ++ ·) ih

private theorem reverse_copies (y : List ℕ) (k : ℕ) :
    (wordCopies y k).reverse = wordCopies y.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wordCopies, List.reverse_append, ih, copies_comm]

/-- The catalogue's reversed implementation agrees with the word-theoretic
curling number of van de Bult et al., at every positive threshold. -/
theorem le_curl_iff_suffix (u : List ℕ) {k : ℕ} (hk : 0 < k) :
    k ≤ curlingNumberRev u.reverse ↔ ∃ y : List ℕ, y ≠ [] ∧ wordCopies y k <:+ u := by
  rw [le_curlingNumberRev_iff _ hk]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y.reverse, by simpa using hy, by simpa [reverse_copies] using h.reverse⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y.reverse, by simpa using hy, by simpa [reverse_copies] using h.reverse⟩

theorem curl_ge_one {u : List ℕ} (hu : u ≠ []) : 1 ≤ curlingNumberRev u.reverse :=
  (le_curl_iff_suffix u (by decide)).mpr ⟨u, hu, by simp [wordCopies]⟩

/-- A sequence of finite words agreeing with the published curling rule at
every positive threshold has exactly the catalogue's prefixes at every index. -/
theorem prefix_eq_of_suffix_rule (W : ℕ → List ℕ) (next : ℕ → ℕ)
    (first : W 0 = [1]) (step : ∀ n, W (n+1) = W n ++ [next n])
    (rule : ∀ n k, 0 < k → (k ≤ next n ↔
      ∃ y : List ℕ, y ≠ [] ∧ wordCopies y k <:+ W n)) :
    ∀ n, W n = gijswijtPrefix (n+1) := by
  intro n
  induction n with
  | zero => simpa [gijswijtPrefix, gijswijtPrefixRev] using first
  | succ n ih =>
    have eqv (k : ℕ) (hk : 0 < k) :
        k ≤ next n ↔ k ≤ curlingNumberRev (W n).reverse :=
      (rule n k hk).trans (le_curl_iff_suffix (W n) hk).symm
    have val : next n = curlingNumberRev (W n).reverse := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact (Nat.not_le_of_lt h) ((eqv _ (by omega)).mpr le_rfl)
      · exact (Nat.not_le_of_lt h) ((eqv _ (by omega)).mp le_rfl)
    rw [step, val, ih]
    simp [gijswijtPrefix, gijswijtPrefixRev, Function.iterate_succ_apply', gijswijtStep]

/-- Lemma 3 of van de Pol: extending a word on the left preserves all
repetition witnesses in the previous word. -/
theorem curl_suffix_mono {u v : List ℕ} (h : u <:+ v) :
    curlingNumberRev u.reverse ≤ curlingNumberRev v.reverse := by
  by_cases zero : curlingNumberRev u.reverse = 0
  · simp [zero]
  have pos : 0 < curlingNumberRev u.reverse := Nat.pos_of_ne_zero zero
  obtain ⟨y, hy, hp⟩ := (le_curl_iff_suffix u pos).mp le_rfl
  exact (le_curl_iff_suffix v pos).mpr ⟨y, hy, hp.trans h⟩

private theorem count_copies (a : ℕ) (y : List ℕ) (k : ℕ) :
    (wordCopies y k).count a = k * y.count a := by
  induction k with
  | zero => simp [wordCopies]
  | succ k ih => simp [wordCopies, ih, Nat.succ_mul, Nat.add_comm]

/-- For a repetition threshold above the total number of delimiters, all
witnesses lie in the trailing part after the last delimiter. -/
theorem curl_cut_at_delimiter (u v : List ℕ) (a k : ℕ)
    (few : (u ++ a :: v).count a < k) :
    k ≤ curlingNumberRev (u ++ a :: v).reverse ↔ k ≤ curlingNumberRev v.reverse := by
  constructor
  · intro hk
    have pos : 0 < k := by omega
    obtain ⟨y, hy, hp⟩ := (le_curl_iff_suffix _ pos).mp hk
    have small := hp.count_le a
    rw [count_copies] at small
    have no : y.count a = 0 := by
      by_contra hn
      have := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn)
      omega
    have absent : a ∉ wordCopies y k := by
      intro ha
      have h := List.count_pos_iff.mpr ha
      simp [count_copies, no] at h
    have tail : a :: v <:+ u ++ a :: v := List.suffix_append ..
    rcases List.suffix_or_suffix_of_suffix hp tail with shorter | longer
    · rcases List.suffix_cons_iff.mp shorter with eq | sub
      · exact (absent (by rw [eq]; simp)).elim
      · exact (le_curl_iff_suffix _ pos).mpr ⟨y, hy, sub⟩
    · exact (absent (longer.subset (List.mem_cons_self ..))).elim
  · intro h
    exact h.trans (curl_suffix_mono ((List.suffix_cons a v).trans (List.suffix_append ..)))

private theorem word_next (n : ℕ) :
    gijswijtPrefix (n+2) = gijswijtPrefix (n+1) ++
      [curlingNumberRev (gijswijtPrefix (n+1)).reverse] := by
  simp [gijswijtPrefix, gijswijtPrefixRev, Function.iterate_succ_apply', gijswijtStep]

/-- A word repeated k times cannot be immediately followed by a value less than k. -/
theorem avoid_repeat_then_small (N k j : ℕ) (y : List ℕ) (hy : y ≠ []) (hj : j < k) :
    ¬ (wordCopies y k ++ [j]) <:+: gijswijtPrefix N := by
  have hk : 0 < k := by omega
  have yl := List.length_pos_iff.mpr hy
  have pos : 0 < (wordCopies y k).length := by
    rw [length_copies]; exact Nat.mul_pos hk yl
  cases N with
  | zero =>
    intro h
    have := h.length_le
    simp [gijswijtPrefix, gijswijtPrefixRev] at this
  | succ n =>
    induction n with
    | zero =>
      intro h
      have len := h.length_le
      change (wordCopies y k ++ [j]).length ≤ 1 at len
      rw [List.length_append] at len
      change (wordCopies y k).length + 1 ≤ 1 at len
      omega
    | succ n ih =>
      rw [word_next, List.infix_concat_iff]
      rintro (h | h)
      · obtain empty | ⟨t, eq, hs⟩ := List.suffix_concat_iff.mp h
        · simp at empty
        · obtain ⟨e, endval⟩ := List.append_singleton_inj.mp eq
          have lower := (le_curl_iff_suffix _ hk).mpr ⟨y, hy, e ▸ hs⟩
          omega
      · exact ih h

theorem gijswijt_avoids_221 (N : ℕ) (u v : List ℕ) :
    gijswijtPrefix N ≠ u ++ [2,2,1] ++ v := by
  intro eq
  apply avoid_repeat_then_small N 2 1 [2] (by decide) (by decide)
  exact ⟨u, v, eq.symm⟩

end OMA.S_oeis_a157261
-- Append after Bridge.lean. The next two lemmas are the finite-word part of
-- Levi van de Pol's Lemmas 5 and 6 as applied to a first-order glue prefix.
namespace OMA.S_oeis_a157261
private theorem take_triple_word {s : List ℕ} {c : ℕ} (hs : CompleteTriples c s) :
    ∀ n, ∃ k w r, CompleteTriples k w ∧ r ≤ 3 ∧ s.take n = w ++ List.replicate r 2 := by
  induction hs with
  | nil =>
    intro n
    exact ⟨0, [], 0, .nil, by decide, by simp⟩
  | delimiter x hx _ ih =>
    intro n
    cases n with
    | zero => exact ⟨0, [], 0, .nil, by decide, rfl⟩
    | succ n =>
      obtain ⟨k,w,r,hw,hr,he⟩ := ih n
      exact ⟨k,x::w,r,.delimiter x hx hw,hr, by simpa using congrArg (List.cons x) he⟩
  | triple x hx _ ih =>
    intro n
    cases n with
    | zero => exact ⟨0, [], 0, .nil, by decide, rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨0, [], 1, .nil, by decide, rfl⟩
      | succ n =>
        cases n with
        | zero => exact ⟨0, [], 2, .nil, by decide, rfl⟩
        | succ n =>
          cases n with
          | zero => exact ⟨0, [], 3, .nil, by decide, rfl⟩
          | succ n =>
            obtain ⟨k,w,r,hw,hr,he⟩ := ih n
            exact ⟨k+1,2::2::2::x::w,r,.triple x hx hw,hr, by simpa using he⟩

private theorem count_twos {s : List ℕ} {k : ℕ} (hs : CompleteTriples k s) :
    s.count 2 = 3*k := by
  induction hs with
  | nil => rfl
  | delimiter x hx _ ih => simp [hx, ih]
  | triple x hx _ ih => simp [hx, ih]; omega

private theorem glue_shape_of_prefix {u s : List ℕ} {k : ℕ}
    (hs : CompleteTriples k s) (hprefix : u <+: s) (hpp : ¬ [2,2] <:+ u) :
    ∃ w : List ℕ, ∃ t : Bool, CompleteTriples (u.count 2 / 3) w ∧
      u = w ++ (if t then [2] else []) := by
  obtain ⟨j,w,r,hw,hr,he⟩ := take_triple_word hs u.length
  rw [← List.prefix_iff_eq_take.mp hprefix] at he
  have hsmall : r ≤ 1 := by
    by_contra!
    have h2 : r = 2 ∨ r = 3 := by omega
    apply hpp
    rw [he]
    rcases h2 with rfl | rfl
    · exact ⟨w, rfl⟩
    · exact ⟨w ++ [2], by simp [List.append_assoc, List.replicate_succ]⟩
  have h01 : r = 0 ∨ r = 1 := by omega
  rcases h01 with rfl | rfl
  · simp at he
    subst u
    exact ⟨w, false, by simpa [count_twos hw] using hw, by simp⟩
  · have hwc := count_twos hw
    have hj : u.count 2 / 3 = j := by rw [he]; simp; omega
    exact ⟨w, true, hj.symm ▸ hw, by simpa using he⟩

/-- It suffices to formalize the published block-prefix theorems in both orders,
and that the first-order glue prefixes have curling number at most one.
The remaining proof works for the exact double scan in the upstream problem. -/
theorem refute_of_level_two_structure (S : ℕ → List ℕ)
    (first : runningGlue S 1 = [2,2,2,3])
    (prefixTwo : ∀ e, ∃ k : ℕ, ∃ w : List ℕ, CompleteTriples k w ∧ runningGlue S (e+1) <+: w)
    (noDouble : ∀ e, ¬ [2,2] <:+ runningGlue S (e+1))
    (blockPrefix : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N) :
    ¬ (¬ a157261.IsMultiplicative) := by
  let g := fun e => (runningGlue S (e+1)).count 2 / 3
  refine refute_of_published_blocks S g ?_ ?_ ?_ blockPrefix
  · dsimp [g]
    rw [first]
    decide
  · intro e
    have hpre : [2,2,2,3] <+: runningGlue S (e+1) := by
      induction e with
      | zero => rw [first]
      | succ e ih => exact ih.trans (List.prefix_append ..)
    obtain ⟨v, hv⟩ := hpre
    dsimp [g]
    rw [← hv]
    simp
  · intro e
    obtain ⟨k,w,h,H⟩ := prefixTwo e
    exact glue_shape_of_prefix h H (noDouble e)
private theorem triples_append {k l : ℕ} {s t : List ℕ}
    (hs : CompleteTriples k s) (ht : CompleteTriples l t) :
    CompleteTriples (k+l) (s++t) := by
  induction hs with
  | nil => simpa using ht
  | delimiter x hx _ ih => exact .delimiter x hx ih
  | triple x hx _ ih =>
    simpa [Nat.succ_add] using CompleteTriples.triple x hx ih

private theorem triples_separator (u : List ℕ) (hu : ∀ x ∈ u, x ≠ 2) : CompleteTriples 0 u := by
  induction u with
  | nil => exact .nil
  | cons x xs ih => exact .delimiter x (hu x (by simp)) (ih (by aesop))

/-- Level-two blocks as in van de Bult et al.; index zero represents B₂⁽²⁾. -/
def levelTwoBlock (Q : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => [2,2,2,3]
  | j+1 => levelTwoBlock Q j ++ levelTwoBlock Q j ++ levelTwoBlock Q j ++ Q j

private theorem levelTwo_triples (Q : ℕ → List ℕ) (hq : ∀ j x, x ∈ Q j → x ≠ 2) :
    ∀ j, ∃ k, CompleteTriples k (levelTwoBlock Q j) := by
  intro j
  induction j with
  | zero => exact ⟨1, .triple 3 (by decide) .nil⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨_, triples_append (triples_append (triples_append hk hk) hk) (triples_separator _ (hq j))⟩

/-- The original 2007 block theorems at levels 1 and 2, and their small initial data,
are sufficient. Each conclusion refers to the catalogue's unmodified raw sequence. -/
theorem refute_of_first_two_block_systems (S Q : ℕ → List ℕ)
    (first : runningGlue S 1 = [2,2,2,3])
    (qglue : ∀ j x, x ∈ Q j → x ≠ 2)
    (levelLink : ∀ e, ∃ j, runningGlue S (e+1) <+: levelTwoBlock Q j)
    (noDouble : ∀ e, ¬ [2,2] <:+ runningGlue S (e+1))
    (blockPrefix : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N) :
    ¬ (¬ a157261.IsMultiplicative) := by
  apply refute_of_level_two_structure S first _ noDouble blockPrefix
  intro e
  obtain ⟨j,hj⟩ := levelLink e
  obtain ⟨k,hk⟩ := levelTwo_triples Q qglue j
  exact ⟨k,_,hk,hj⟩


private theorem glue_ends_block (S : ℕ → List ℕ) (j : ℕ) :
    ∃ u, gluedBlock S j = u ++ runningGlue S j := by
  induction j with
  | zero => exact ⟨[1,1], rfl⟩
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨gluedBlock S j ++ u, ?_⟩
    change (gluedBlock S j ++ gluedBlock S j) ++ S j = _
    simpa only [runningGlue, List.append_assoc] using
      congrArg (fun w => (gluedBlock S j ++ w) ++ S j) hu

private theorem block_begins_one (S : ℕ → List ℕ) (j : ℕ) :
    ∃ u, gluedBlock S j = 1 :: u := by
  induction j with
  | zero => exact ⟨[1,2], rfl⟩
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u ++ gluedBlock S j ++ S j, by simp [gluedBlock, hu, List.append_assoc]⟩

/-- If an actual first-order block ended in 22, duplication would put 221 in the
    raw sequence, which the curling rule forbids. -/
theorem no_double_of_no_221 (S : ℕ → List ℕ)
    (blockPrefix : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N)
    (avoid : ∀ N (u v : List ℕ), gijswijtPrefix N ≠ u ++ [2,2,1] ++ v) (e : ℕ) :
    ¬ [2,2] <:+ runningGlue S (e+1) := by
  intro suff
  let j := e+1
  obtain ⟨mid,hmid⟩ := suff
  obtain ⟨pre,hpre⟩ := glue_ends_block S j
  obtain ⟨post,hpost⟩ := block_begins_one S j
  obtain ⟨N,v,hv⟩ := blockPrefix (j+1)
  apply avoid N (pre ++ mid) (post ++ S j ++ v)
  rw [← hv, gluedBlock]
  calc
    ((gluedBlock S j ++ gluedBlock S j) ++ S j) ++ v =
      (((pre ++ (mid ++ [2,2])) ++ (1 :: post)) ++ S j) ++ v := by
        apply congrArg (· ++ v); apply congrArg (· ++ S j); congr 1
        · simpa [j, ← hmid] using hpre
    _ = _ := by simp [List.append_assoc]


end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261
private theorem raw_prefix_mono {m n : ℕ} (h : m ≤ n) :
    gijswijtPrefix m <+: gijswijtPrefix n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih => exact ih.trans (word_succ n)

private theorem take_delimited (u w : List ℕ) (d : ℕ) (hu : d ∉ u) :
    (u ++ d :: w).takeWhile (· != d) = u := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≠ d := by intro e; exact hu (by simp [e])
    have hxs : d ∉ xs := by aesop
    simpa [hx] using congrArg (List.cons x) (ih hxs)

private theorem delimited_eq {u v : List ℕ} {d : ℕ} (hu : d ∉ u) (hv : d ∉ v)
    (h : u ++ [d] <+: v ++ [d]) : u = v := by
  obtain ⟨w, hw⟩ := h
  have hh := congrArg (List.takeWhile (· != d)) hw
  simpa only [List.append_assoc, List.cons_append, List.nil_append, take_delimited u w d hu,
    take_delimited v [] d hv] using hh

theorem initial_glue_data : gijswijtPrefix 10 = [1,1,2,1,1,2,2,2,3,1] := by decide

theorem first_glue_of_block_prefix (S : ℕ → List ℕ) (hu : 1 ∉ S 0)
    (blockPrefix : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N) :
    runningGlue S 1 = [2,2,2,3] := by
  have head : [1,1,2,1,1,2] ++ S 0 ++ [1] <+: gluedBlock S 2 :=
    ⟨[1,2,1,1,2] ++ S 0 ++ S 1, by simp [gluedBlock, List.append_assoc]⟩
  obtain ⟨N,hN⟩ := blockPrefix 2
  have hten := raw_prefix_mono (Nat.le_max_right N 10)
  have hfull := (head.trans hN).trans (raw_prefix_mono (Nat.le_max_left N 10))
  rw [initial_glue_data] at hten
  have cmp := List.prefix_or_prefix_of_prefix hfull hten
  simp only [List.cons_append, List.nil_append, List.cons_prefix_cons,
    true_and] at cmp
  have hnot : 1 ∉ ([2,2,3] : List ℕ) := by decide
  have hval : S 0 = [2,2,3] := by
    rcases cmp with l | r
    · exact delimited_eq hu hnot l
    · exact (delimited_eq hnot hu r).symm
  simp [runningGlue, hval]

private theorem levelTwo_no_one (Q : ℕ → List ℕ) (hq : ∀ j x, x ∈ Q j → 3 ≤ x) :
    ∀ j, 1 ∉ levelTwoBlock Q j := by
  intro j
  induction j with
  | zero => change 1 ∉ ([2,2,2,3] : List ℕ); decide
  | succ j ih =>
    have h1 : 1 ∉ Q j := by intro h; have := hq j 1 h; omega
    simp [levelTwoBlock, ih, h1]

theorem refute_of_order_links (S Q : ℕ → List ℕ)
    (qglue : ∀ j x, x ∈ Q j → 3 ≤ x)
    (levelLink : ∀ e, ∃ j, runningGlue S (e+1) <+: levelTwoBlock Q j)
    (blockPrefix : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N) :
    ¬ (¬ a157261.IsMultiplicative) := by
  have hs : 1 ∉ S 0 := by
    obtain ⟨j,hj⟩ := levelLink 0
    intro hh
    exact levelTwo_no_one Q qglue j (hj.subset (by simp [runningGlue, hh]))
  refine refute_of_first_two_block_systems S Q (first_glue_of_block_prefix S hs blockPrefix)
    ?_ levelLink (no_double_of_no_221 S blockPrefix gijswijt_avoids_221) blockPrefix
  intro j x hx
  have := qglue j x hx
  omega

end OMA.S_oeis_a157261
-- Finite-string content of van de Bult, Gijswijt, Linderman, Sloane and Wilks,
-- Journal of Integer Sequences 10 (2007), Lemma 3.2, specialized to level one.
namespace OMA.S_oeis_a157261

private theorem prefix_before_delimiter {w : List ℕ} {d : ℕ} (hw : d ∉ w)
    (a b : List ℕ) (h : w <+: a ++ d :: b) : w <+: a := by
  induction a generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons x xs =>
      have e := (List.cons_prefix_cons.mp h).1
      exact (hw (by simp [e])).elim
  | cons y ys ih =>
    cases w with
    | nil => simp
    | cons x xs =>
      obtain ⟨rfl,hx⟩ := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (by aesop) hx⟩

/-- An occurrence not containing d cannot overlap the d separator. Retain its
    location so uniqueness below is about positions, including repeated words. -/
private theorem occurrence_split {d : ℕ} {w : List ℕ} (hw : d ∉ w) (a b p r : List ℕ)
    (h : (p ++ w) ++ r = a ++ d :: b) :
    (p ++ w <+: a) ∨ ∃ q, p = a ++ d :: q ∧ (q ++ w) ++ r = b := by
  induction a generalizing p with
  | nil =>
    cases p with
    | nil =>
      left
      exact prefix_before_delimiter hw [] b ⟨r, by simpa using h⟩
    | cons x p =>
      obtain ⟨rfl,ht⟩ := List.cons.inj h
      exact Or.inr ⟨p,rfl,ht⟩
  | cons x a ih =>
    cases p with
    | nil =>
      left
      exact prefix_before_delimiter hw (x::a) b ⟨r, by simpa using h⟩
    | cons z p =>
      obtain ⟨rfl,ht⟩ := List.cons.inj h
      rcases ih p ht with hleft | ⟨q,hp,hq⟩
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl,hleft⟩)
      · exact Or.inr ⟨q,congrArg (List.cons z) hp,hq⟩

private theorem infix_split {d : ℕ} {w a b : List ℕ} (hw : d ∉ w) (h : w <:+: a ++ d :: b) :
    w <:+: a ∨ w <:+: b := by
  obtain ⟨p,r,h⟩ := h
  rcases occurrence_split hw a b p r h with ⟨q,hq⟩ | ⟨q,_,hq⟩
  · exact Or.inl ⟨p,q,hq⟩
  · exact Or.inr ⟨q,r,hq⟩

/-- The first 1 and the final separator are displayed, so the invariant composes
    when two blocks are concatenated. -/
private def Longest (b t : List ℕ) : Prop :=
  ∃ q, b = (1::q) ++ 1 :: t ∧
    ∀ w : List ℕ, 1 ∉ w → w <:+: (1::q) → w.length < t.length

private theorem Longest.bound {b t : List ℕ} (hb : Longest b t) {w : List ℕ}
    (hw : 1 ∉ w) (hi : w <:+: b) : w.length ≤ t.length := by
  obtain ⟨q,rfl,hq⟩ := hb
  rcases infix_split hw hi with h | h
  · exact (hq w hw h).le
  · exact h.sublist.length_le

private theorem block_longest (S : ℕ → List ℕ) (j : ℕ) (hn : ∀ i < j, S i ≠ []) :
    Longest (gluedBlock S j) (runningGlue S j) := by
  induction j with
  | zero =>
    refine ⟨[],rfl,?_⟩
    intro w h hmem
    have hm : w <:+: [] ∨ w <:+: [] := infix_split (a:=[]) (b:=[]) h hmem
    rcases hm with hle | hle <;> have := hle.sublist.length_le <;> simp_all [runningGlue]
  | succ j ih =>
    obtain ⟨q,hb,hq⟩ := ih (fun i hi => hn i (by omega))
    have hlong : Longest (gluedBlock S j) (runningGlue S j) := ⟨q,hb,hq⟩
    let q' := q ++ 1 :: runningGlue S j
    have hstart : gluedBlock S j = 1 :: q' := by simpa [q'] using hb
    have hlen : (runningGlue S j).length < (runningGlue S (j+1)).length := by
      simp [runningGlue, List.length_pos_iff.mpr (hn j (by omega))]
    refine ⟨q' ++ 1::q, ?_, ?_⟩
    · change (gluedBlock S j ++ gluedBlock S j) ++ S j = _
      calc
        _ = ((1::q') ++ ((1::q) ++ 1::runningGlue S j)) ++ S j := by
          apply congrArg (· ++ S j); congr 1
        _ = _ := by simp [runningGlue, List.append_assoc]
    · intro w hw hi
      change w <:+: (1::q') ++ 1::q at hi
      rcases infix_split hw hi with h | h
      · rw [← hstart] at h
        exact (hlong.bound hw h).trans_lt hlen
      · exact (hq w hw (List.infix_cons h)).trans hlen

theorem runningGlue_no_one_upto (S : ℕ → List ℕ) (j : ℕ) (hn : ∀ i < j, 1 ∉ S i) :
    1 ∉ runningGlue S j := by
  induction j with
  | zero => change 1 ∉ ([2] : List ℕ); decide
  | succ j ih => simp [runningGlue, ih (fun i hi => hn i (by omega)), hn j (by omega)]

/-- Any occurrence of the full running glue must end at the block's last position. -/
theorem runningGlue_unique_position_upto (S : ℕ → List ℕ) (j : ℕ)
    (hn : ∀ i < j, S i ≠ []) (hs : ∀ i < j, 1 ∉ S i) (p r : List ℕ)
    (occ : (p ++ runningGlue S j) ++ r = gluedBlock S j) : r = [] := by
  obtain ⟨q,hb,hq⟩ := block_longest S j hn
  have hfree := runningGlue_no_one_upto S j hs
  rw [hb] at occ
  rcases occurrence_split hfree (1::q) (runningGlue S j) p r occ with ⟨z,hz⟩ | ⟨z,_,hz⟩
  · exact (Nat.lt_irrefl _ (hq _ hfree ⟨p,z,hz⟩)).elim
  · have hlen := congrArg List.length hz
    simp at hlen
    exact List.length_eq_zero_iff.mp (by omega)

theorem runningGlue_unique_position (S : ℕ → List ℕ)
    (hn : ∀ i, S i ≠ []) (hs : ∀ i, 1 ∉ S i) (j : ℕ) (p r : List ℕ)
    (occ : (p ++ runningGlue S j) ++ r = gluedBlock S j) : r = [] :=
  runningGlue_unique_position_upto S j (fun i _ => hn i) (fun i _ => hs i) p r occ

/-- In any finite repetition of a first-order block, an occurrence of its final
glue can end only at a block boundary. This is the remark following Lemma 3.2
in the 2007 paper, with the suffix identified as an exact number of blocks. -/
theorem runningGlue_occurrence_in_copies (S : ℕ → List ℕ)
    (j : ℕ) (hn : ∀ i < j, S i ≠ []) (hs : ∀ i < j, 1 ∉ S i) (k : ℕ) (p r : List ℕ)
    (occ : (p ++ runningGlue S j) ++ r = wordCopies (gluedBlock S j) k) :
    ∃ l ≤ k, r = wordCopies (gluedBlock S j) l := by
  let B := gluedBlock S j
  let T := runningGlue S j
  change (p ++ T) ++ r = wordCopies B k at occ
  change ∃ l ≤ k, r = wordCopies B l
  induction k generalizing p r with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    change (p ++ T) ++ r = [] at occ
    simpa only [wordCopies] using (List.append_eq_nil_iff.mp occ).2
  | succ k ih =>
    have rightCopies (i : ℕ) : wordCopies B (i+1) = wordCopies B i ++ B := by
      induction i with
      | zero => simp [wordCopies]
      | succ i hi => simpa [wordCopies, List.append_assoc] using congrArg (B ++ ·) hi
    obtain ⟨u,hu⟩ := block_begins_one S j
    change B = 1::u at hu
    have split : (p ++ T) ++ r = wordCopies B k ++ 1::u := by simpa only [rightCopies, ← hu] using occ
    rcases occurrence_split (runningGlue_no_one_upto S j hs) (wordCopies B k) u p r split with
      ⟨v,hv⟩ | ⟨v,_,hv⟩
    · obtain ⟨l,hl,he⟩ := ih p v hv
      refine ⟨l+1, by omega, ?_⟩
      rw [rightCopies] at occ ⊢
      have heq : r = v ++ B := List.append_cancel_left (as := p ++ T) (by
        have := occ.trans (congrArg (· ++ B) hv.symm)
        simpa only [List.append_assoc] using this)
      rw [heq, he]
    · have e : ((1::v) ++ T) ++ r = B := by simpa [hu] using congrArg (List.cons 1) hv
      exact ⟨0, by omega, runningGlue_unique_position_upto S j hn hs _ r e⟩

private theorem copies_add_blocks (y : List ℕ) (i j : ℕ) :
    wordCopies y (i+j) = wordCopies y i ++ wordCopies y j := by
  induction i with
  | zero => simp [wordCopies]
  | succ i ih => simp [Nat.succ_add, wordCopies, ih, List.append_assoc]

/-- At the junction following B·B, any repeated suffix whose period contains
the base symbol has exactly two copies and its period is B. This is the
boundary case of Lemma 3.3 for level one. -/
theorem repeated_suffix_with_one_at_doubling (S : ℕ → List ℕ)
    (j : ℕ) (hn : ∀ i < j, S i ≠ []) (hs : ∀ i < j, 1 ∉ S i)
    (y : List ℕ) (hy : 1 ∈ y) (k : ℕ) (hk : 2 ≤ k)
    (rep : wordCopies y k <:+ wordCopies (gluedBlock S j) 2) :
    y = gluedBlock S j ∧ k = 2 := by
  let B := gluedBlock S j
  let T := runningGlue S j
  change wordCopies y k <:+ wordCopies B 2 at rep
  have y2 : y ++ y <:+ wordCopies B 2 := by
    have he : wordCopies y k = wordCopies y (k-2) ++ (y++y) := by
      calc
        _ = wordCopies y ((k-2)+2) := by congr 1; omega
        _ = _ := by rw [copies_add_blocks]; simp [wordCopies]
    rw [he] at rep
    exact (List.suffix_append ..).trans rep
  have yend : y <:+ wordCopies B 2 := (List.suffix_append ..).trans y2
  obtain ⟨a0,hB⟩ := glue_ends_block S j
  have Tend : T <:+ wordCopies B 2 := by
    refine ⟨B++a0,?_⟩
    change (B++a0)++T = B++(B++[])
    have e : B = a0 ++ T := hB
    simp [List.append_assoc, ← e]
  have within : T <:+ y := by
    rcases List.suffix_or_suffix_of_suffix Tend yend with H|H
    · exact H
    · exact (runningGlue_no_one_upto S j hs (H.subset hy)).elim
  obtain ⟨a,ha⟩ := within
  obtain ⟨p,hp⟩ := y2
  have occ : ((p++a)++T)++y = wordCopies B 2 := by simpa [List.append_assoc, ha] using hp
  obtain ⟨l,hl,hY⟩ := runningGlue_occurrence_in_copies S j hn hs 2 (p++a) y occ
  change y = wordCopies B l at hY
  have lenb : 0 < B.length := by obtain ⟨z,hz⟩ := block_begins_one S j; simp [B,hz]
  have llen := rep.sublist.length_le
  rw [length_copies, length_copies] at llen
  change y = B ∧ k = 2
  interval_cases l
  · exact (by simpa [hY, wordCopies] using hy : False).elim
  · have e : y = B := by simpa [wordCopies] using hY
    rw [e] at llen
    have := Nat.le_of_mul_le_mul_right llen lenb
    exact ⟨e, by omega⟩
  · have eql := congrArg List.length hY
    rw [length_copies] at eql
    have twice := Nat.mul_le_mul_right y.length hk
    omega


end OMA.S_oeis_a157261
-- The first-level interior-glue argument in van de Bult et al., Theorem 3.1.
namespace OMA.S_oeis_a157261

private theorem forbidden_after_glue (S : ℕ → List ℕ) (j : ℕ)
    (hn : ∀ i < j, S i ≠ []) (hs : ∀ i < j, 1 ∉ S i)
    (k x : ℕ) (hx : x ≠ 1) : ¬ (runningGlue S j ++ [x]) <:+: wordCopies (gluedBlock S j) k := by
  rintro ⟨p,r,hh⟩
  have occ : (p ++ runningGlue S j) ++ (x::r) = wordCopies (gluedBlock S j) k := by
    simpa [List.append_assoc] using hh
  obtain ⟨l,_,hl⟩ := runningGlue_occurrence_in_copies S j hn hs k p (x::r) occ
  cases l with
  | zero => simp [wordCopies] at hl
  | succ l =>
    obtain ⟨u,hu⟩ := block_begins_one S j
    have : x = 1 := (List.cons.inj (by simpa [wordCopies, hu] using hl)).1
    exact hx this

private theorem copies_two_suffix {y : List ℕ} {k : ℕ} (hk : 2 ≤ k) :
    y ++ y <:+ wordCopies y k := by
  refine ⟨wordCopies y (k-2),?_⟩
  calc
    _ = wordCopies y (k-2) ++ wordCopies y 2 := by simp [wordCopies]
    _ = wordCopies y ((k-2)+2) := (copies_add_blocks ..).symm
    _ = _ := by congr 1; omega

private theorem subword_copies_free (d : ℕ) (y : List ℕ) (h : d ∉ y) (k : ℕ) :
    d ∉ wordCopies y k := by induction k with
  | zero => simp [wordCopies]
  | succ k ih => simp [wordCopies, ih, h]

/-- Any suffix of a marked word which does not contain its marker is contained
in the part after the marker. -/
private theorem suffix_past_delimiter (d : ℕ) (a t w : List ℕ) (hf : d ∉ w)
    (h : w <:+ a ++ d::t) : w <:+ t := by
  have ht : d :: t <:+ a ++ d :: t := List.suffix_append ..
  rcases List.suffix_or_suffix_of_suffix h ht with h'|h'
  · rcases List.suffix_cons_iff.mp h' with h'|h'
    · exact (hf (by simp [h'])).elim
    · exact h'
  · exact (hf (h'.subset (by simp))).elim

/-- Once a nonempty prefix of a glue is present, the base-letter part of the word
cannot participate in any suffix power of exponent at least two. -/
theorem suffix_power_inside_glue (S : ℕ → List ℕ) (j : ℕ)
    (hn : ∀ i < j, S i ≠ []) (hs : ∀ i < j, 1 ∉ S i)
    (v y : List ℕ) (hv : v ≠ []) (hv1 : 1 ∉ v)
    (k : ℕ) (hk : 2 ≤ k)
    (rep : wordCopies y k <:+ wordCopies (gluedBlock S j) 2 ++ v) :
    wordCopies y k <:+ runningGlue S j ++ v := by
  let B := gluedBlock S j
  let T := runningGlue S j
  change wordCopies y k <:+ wordCopies B 2 ++ v at rep
  change wordCopies y k <:+ T ++ v
  obtain ⟨q,hq,_⟩ := block_longest S j hn
  have shape : wordCopies B 2 ++ v = (B ++ (1::q)) ++ 1 :: (T++v) := by
    change (B ++ (B ++ [])) ++ v = _
    have hB : B = (1::q) ++ 1::T := hq
    conv_lhs => lhs; rhs; lhs; rw [hB]
    simp [List.append_assoc]
  have tfree : 1 ∉ T := runningGlue_no_one_upto S j hs
  have tvfree : 1 ∉ T++v := by simp [tfree, hv1]
  have powfree : 1 ∉ y := by
    intro hy
    have y2 := (copies_two_suffix hk).trans rep
    have yend : y <:+ wordCopies B 2 ++ v := (List.suffix_append ..).trans y2
    have Tend : T++v <:+ wordCopies B 2 ++ v := by
      rw [shape]
      exact (List.suffix_cons ..).trans (List.suffix_append ..)
    have tsub : T++v <:+ y := by
      rcases List.suffix_or_suffix_of_suffix Tend yend with h|h
      · exact h
      · exact (tvfree (h.subset hy)).elim
    obtain ⟨a,ha⟩ := tsub
    obtain ⟨p,hp⟩ := y2
    have hright : (p ++ y) ++ a ++ T = wordCopies B 2 := by
      apply List.append_cancel_right (bs := v)
      calc
        _ = p ++ (y ++ (a ++ (T ++ v))) := by simp [List.append_assoc]
        _ = _ := by simpa only [ha] using hp
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil hv
    have hin : T ++ [x] <:+: y := by
      refine ⟨a,xs,?_⟩
      simpa [List.append_assoc] using ha
    have hyin : y <:+: wordCopies B 2 := by
      refine ⟨p,a++T,?_⟩
      simpa [List.append_assoc] using hright
    exact forbidden_after_glue S j hn hs 2 x (by aesop) (hin.trans hyin)
  rw [shape] at rep
  exact suffix_past_delimiter 1 _ _ _ (subword_copies_free 1 y powfree k) rep

theorem curl_during_glue (S : ℕ → List ℕ) (j : ℕ)
    (hn : ∀ i < j, S i ≠ []) (hs : ∀ i < j, 1 ∉ S i)
    (v : List ℕ) (hv : v ≠ []) (hv1 : 1 ∉ v) :
    curlingNumberRev (wordCopies (gluedBlock S j) 2 ++ v).reverse =
      curlingNumberRev (runningGlue S j ++ v).reverse := by
  let B := gluedBlock S j
  let T := runningGlue S j
  let a := curlingNumberRev (wordCopies B 2 ++ v).reverse
  let b := curlingNumberRev (T++v).reverse
  change a = b
  obtain ⟨q,hB⟩ := glue_ends_block S j
  have tail : T++v <:+ wordCopies B 2 ++ v := by
    refine ⟨B++q,?_⟩
    change _ = (B ++ (B ++ [])) ++ v
    have hB' : B = q ++ T := hB
    simp [hB', List.append_assoc]
  have hba : b ≤ a := curl_suffix_mono tail
  have hb : 1 ≤ b := curl_ge_one (by simp [hv])
  by_contra! hne
  have ha : 2 ≤ a := by omega
  obtain ⟨y,hne',hrep⟩ := (le_curl_iff_suffix _ (by omega : 0 < a)).mp (le_refl a)
  have hab : a ≤ b := (le_curl_iff_suffix _ (by omega : 0 < a)).mpr
    ⟨y,hne',suffix_power_inside_glue S j hn hs v y hv hv1 a ha hrep⟩
  omega

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem val_ne_at_ruler_jump {r a : ℕ} (hr : 0 < r) (ha : 0 < a)
    (hd : 2^(r.factorization 2) ∣ a) : (a+r).factorization 2 ≠ a.factorization 2 := by
  let e := r.factorization 2
  let u : ℕ := 2^e
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨v,hv⟩ : u ∣ r := Nat.ordProj_dvd r 2
  obtain ⟨w,hw⟩ : u ∣ a := hd
  have hv' : v ≠ 0 := by intro hz; simp [hz] at hv; omega
  have hw' : w ≠ 0 := by intro hz; simp [hz] at hw; omega
  have he : u.factorization 2 = e := Nat.factorization_pow_self Nat.prime_two
  have hodd : ¬ 2 ∣ v := by
    intro even
    have high : 2^(e+1) ∣ r := by
      obtain ⟨l,hl⟩ := even
      exact ⟨l, by rw [hv, hl]; dsimp [u]; ring⟩
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hr.ne'] at high
    dsimp [e] at high
    omega
  have sum : a+r = u*(w+v) := by rw [hw,hv, Nat.mul_add]
  have hwn : w+v ≠ 0 := by omega
  rw [sum, hw, Nat.factorization_mul hu.ne' hwn, Nat.factorization_mul hu.ne' hw', Finsupp.add_apply, Finsupp.add_apply, he]
  intro h
  have hpar (x : ℕ) (hx : x ≠ 0) : 2 ∣ x ↔ 1 ≤ x.factorization 2 := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hx)
  have eqpar : 2 ∣ w+v ↔ 2 ∣ w := by rw [hpar _ hwn, hpar _ hw']; omega
  omega

/-- If consecutive ruler symbols match their translates at all r-1 interior
positions, then the necessarily missing comparison is exactly a dyadic boundary. -/
theorem ruler_period_from_interior (r n : ℕ) (hr : 0 < r)
    (same : ∀ i, 0 < i → i < r →
      (n+i+r).factorization 2 = (n+i).factorization 2) :
    r = 2^(r.factorization 2) ∧ r ∣ n := by
  let u := 2^(r.factorization 2)
  have hu : 0 < u := by dsimp [u]; positivity
  have hur : u ≤ r := Nat.ordProj_le 2 hr.ne'
  let i := u - n%u
  have hmod := Nat.mod_lt n hu
  have hi : 0 < i := by dsimp [i]; omega
  have hiu : i ≤ u := Nat.sub_le _ _
  have hdiv : u ∣ n+i := by
    refine ⟨n/u + 1,?_⟩
    have h := Nat.mod_add_div n u
    rw [Nat.mul_add, Nat.mul_one]
    dsimp [i]
    omega
  have hri : r ≤ i := by
    by_contra!
    exact val_ne_at_ruler_jump hr (by omega) hdiv (same i hi (by omega))
  have he : r = u := by omega
  refine ⟨he,?_⟩
  rw [he, Nat.dvd_iff_mod_eq_zero]
  dsimp [i] at hri
  omega

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

/-- Write a level-1 word backwards, with each (also reversed) glue chunk followed
    by the pair of ones. This makes a suffix-square an ordinary prefix-square. -/
def markedWord : List (List ℕ) → List ℕ
  | [] => []
  | d::ds => (d ++ [1,1]) ++ markedWord ds

private theorem clear_marker_prefix (a : List ℕ) {b c : List ℕ} (h : a ++ b <+: a ++ c) : b <+: c := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,List.append_cancel_left (as:=a) (by simpa [List.append_assoc] using hz)⟩

private theorem read_marked_word (ds : List (List ℕ)) (clean : ∀ d ∈ ds, 1 ∉ d)
    (p : List ℕ) (b : ℕ) (z : List ℕ) (hb : b ≠ 1) (h : p ++ b::z <+: markedWord ds) :
    ∃ as bs u, ds = as ++ bs ∧ p = markedWord as ++ u ∧ 1 ∉ u ∧ u ++ b::z <+: markedWord bs := by
  induction ds generalizing p with
  | nil =>
    obtain ⟨w,hw⟩ := h
    simp [markedWord, List.append_assoc] at hw
  | cons d ds ih =>
    let c := d ++ [1,1]
    change p ++ b::z <+: c ++ markedWord ds at h
    have hp : p <+: c ++ markedWord ds := (List.prefix_append ..).trans h
    have hc : c <+: c ++ markedWord ds := List.prefix_append ..
    by_cases hcp : c.length ≤ p.length
    · obtain ⟨v,hv⟩ := List.prefix_of_prefix_length_le hc hp hcp
      have hrest : v ++ b::z <+: markedWord ds := clear_marker_prefix c (by
        simpa [← hv, List.append_assoc] using h)
      obtain ⟨as,bs,u,hab,he,hu,hb'⟩ := ih (by aesop) v hrest
      refine ⟨d::as,bs,u,by simp [hab],?_,hu,hb'⟩
      simpa [markedWord, c, List.append_assoc, ← hv, he]
    · have hdl : p.length ≤ d.length := by
        by_contra!
        have cl : c.length = d.length+2 := by simp [c]
        have pl : p.length = (d++[1]).length := by simp; omega
        have hshort : d++[1] <+: c ++ markedWord ds :=
          ⟨1::markedWord ds,by simp [c,List.append_assoc]⟩
        have eq := (List.prefix_of_prefix_length_le hp hshort pl.le).eq_of_length_le pl.ge
        rw [eq] at h
        have hh : b::z <+: 1::markedWord ds := clear_marker_prefix (d++[1]) (by
          simpa [c,List.append_assoc] using h)
        exact hb (List.cons_prefix_cons.mp hh).1
      have hd : d <+: c ++ markedWord ds := ⟨[1,1]++markedWord ds,by simp [c,List.append_assoc]⟩
      have pu := List.prefix_of_prefix_length_le hp hd hdl
      exact ⟨[],d::ds,p,rfl,rfl,fun hp1 => clean d (by simp) (pu.subset hp1),h⟩

private theorem read_one_marker {a b u v : List ℕ} (ha : 1 ∉ a) (hb : 1 ∉ b)
    (h : (a++[1,1])++u <+: (b++[1,1])++v) : a = b ∧ u <+: v := by
  obtain ⟨tail,he⟩ := h
  have htake := congrArg (List.takeWhile (· != 1)) he
  have eq : a = b := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, take_delimited _ _ _ ha,
      take_delimited _ _ _ hb] using htake
  subst b
  exact ⟨rfl,⟨tail,List.append_cancel_left (as:=a++[1,1]) (by simpa only [List.append_assoc] using he)⟩⟩

private theorem read_whole_markers (xs ys : List (List ℕ)) (u : List ℕ)
    (hx : ∀ d ∈ xs, 1 ∉ d) (hy : ∀ d ∈ ys, 1 ∉ d) (h : markedWord xs ++ u <+: markedWord ys) :
    ∃ zs, ys = xs++zs ∧ u <+: markedWord zs := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,rfl,by simpa [markedWord] using h⟩
  | cons d xs ih =>
    cases ys with
    | nil =>
      obtain ⟨v,hv⟩ := h
      simp [markedWord,List.append_assoc] at hv
    | cons e ys =>
      have hh : (d++[1,1]) ++ (markedWord xs ++ u) <+: (e++[1,1]) ++ markedWord ys := by
        simpa [markedWord, List.append_assoc] using h
      obtain ⟨rfl,ht⟩ := read_one_marker (hx d (by simp)) (hy e (by simp)) hh
      obtain ⟨z,hz,hu⟩ := ih ys (by aesop) (by aesop) ht
      exact ⟨z,by simp [hz],hu⟩

/-- Align a square starting at a complete chunk boundary. The two copies have
    equal intervening chunks. The middle chunk must start with the unmatched
    piece z and continue with exactly the first chunk. -/
theorem marked_square_alignment (d0 : List ℕ) (tail0 : List (List ℕ)) (y : List ℕ)
    (clean : ∀ d ∈ d0::tail0, 1 ∉ d) (hd : d0 ≠ []) (hy : 1 ∈ y)
    (sq : y++y <+: markedWord (d0::tail0)) :
    ∃ middle : List (List ℕ), ∃ z : List ℕ, ∃ rest : List (List ℕ),
      tail0 = middle ++ (z++d0) :: (middle++rest) ∧
      y = markedWord (d0::middle) ++ z ∧ 1 ∉ z ∧ z <+: markedWord rest := by
  obtain ⟨b,z0,hy0⟩ := List.exists_cons_of_ne_nil (show y ≠ [] by intro a; simp [a] at hy)
  obtain ⟨c,t0,hd0⟩ := List.exists_cons_of_ne_nil hd
  have hb : b ≠ 1 := by
    have eq := (List.cons_prefix_cons.mp (by
      simpa only [hy0,hd0,markedWord,List.cons_append] using sq)).1
    have hc := clean d0 (by simp)
    aesop
  have hp : y ++ b::z0 <+: markedWord (d0::tail0) := by simpa only [← hy0] using sq
  obtain ⟨as,bs,z,hab,he,hz,hrest⟩ := read_marked_word _ clean y b z0 hb hp
  rw [← hy0] at hrest
  cases as with
  | nil => simp [markedWord] at he; exact (hz (he ▸ hy)).elim
  | cons a as =>
    obtain ⟨rfl,htail⟩ := List.cons.inj hab
    cases bs with
    | nil =>
      obtain ⟨w,hw⟩ := hrest
      simp [markedWord,he,List.append_assoc] at hw
    | cons b0 bs =>
      have adef : 1 ∉ d0 := clean d0 (by simp)
      have bdef : 1 ∉ b0 := clean b0 (by simp [htail])
      have ht : ((z++d0)++[1,1]) ++ (markedWord as ++z) <+: (b0++[1,1]) ++ markedWord bs := by
        simpa [he,markedWord,List.append_assoc] using hrest
      obtain ⟨hb0,hmore⟩ := read_one_marker (by simp [hz,adef]) bdef ht
      obtain ⟨r,hr,hlast⟩ := read_whole_markers as bs z (by aesop) (by aesop) hmore
      exact ⟨as,z,r,by simp [htail, ← hb0, hr],he,hz,hlast⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

/-- Complete chunks in reverse chronological order, with each payload reversed. -/
def chunksBack (F : ℕ → List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | k+1 => (F ((k+1).factorization 2)).reverse :: chunksBack F k

private theorem back_length (F : ℕ → List ℕ) (k : ℕ) : (chunksBack F k).length = k := by
  induction k <;> simp_all [chunksBack]

private theorem back_read (F : ℕ → List ℕ) {k i : ℕ} (hi : i < k) :
    (chunksBack F k)[i]? = some (F ((k-i).factorization 2)).reverse := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [chunksBack]
    | succ i => simpa [chunksBack] using ih (i:=i) (by omega)

private theorem interior_equality (d b : List ℕ) (middle rest : List (List ℕ))
    {i : ℕ} (hi : i < middle.length) :
    (d::(middle ++ b::(middle++rest)))[i+1]? =
    (d::(middle ++ b::(middle++rest)))[middle.length+1+i+1]? := by
  simp [List.getElem?_append, hi, show ¬ middle.length+1+i < middle.length by omega,
    show middle.length+1+i-middle.length = i+1 by omega]

private theorem middle_equality (d b : List ℕ) (middle rest : List (List ℕ)) :
    (d::(middle ++ b::(middle++rest)))[middle.length+1]? = some b := by
  simp [List.getElem?_append]

private theorem first_remainder (d b c : List ℕ) (middle rest : List (List ℕ)) :
    (d::(middle ++ b::(middle++c::rest)))[2*(middle.length+1)]? = some c := by
  rw [show 2*(middle.length+1) = (middle.length+1+middle.length)+1 by omega]
  simp [List.getElem?_append, show ¬ middle.length+1+middle.length < middle.length by omega,
    show middle.length+1+middle.length-middle.length=middle.length+1 by omega]

private theorem aligned_ruler_gap (F : ℕ → List ℕ) (hinj : Function.Injective F)
    (k : ℕ) (d b : List ℕ) (m rest : List (List ℕ))
    (he : chunksBack F k = d::(m++b::(m++rest))) :
    let r := m.length+1
    r = 2^(r.factorization 2) ∧ r ∣ k := by
  let r := m.length+1
  let n := rest.length
  have leng : k = n+2*r := by
    have hh := congrArg List.length he
    simp [back_length] at hh
    dsimp [n,r]
    omega
  have same : ∀ u, 0<u → u<r →
      (n+u+r).factorization 2 = (n+u).factorization 2 := by
    intro u hu hur
    let a := r-u-1
    have ha : a < m.length := by dsimp [a,r] at *; omega
    have h := interior_equality d b m rest ha
    rw [← he] at h
    have h1 : a+1 < k := by omega
    have h2 : m.length+1+a+1 < k := by dsimp [a,r] at *; omega
    rw [back_read F h1,back_read F h2] at h
    have hh := List.reverse_inj.mp (Option.some.inj h)
    rw [show k-(a+1) = n+u+r by dsimp [a]; omega,
      show k-(m.length+1+a+1) = n+u by change k-(r+a+1)=n+u; dsimp [a]; omega] at hh
    exact hinj hh
  obtain ⟨hr,hd⟩ := ruler_period_from_interior r n (by dsimp [r]; omega) same
  refine ⟨hr,?_⟩
  change r ∣ k
  rw [leng]
  exact dvd_add hd (dvd_mul_left _ _)

private theorem val_gap_at_alignment {k r : ℕ} (hr : 0 < r) (hle : 2*r ≤ k)
    (hpow : r = 2^(r.factorization 2)) (hd : r ∣ k)
    (hkval : k.factorization 2 ≤ (k-r).factorization 2) :
    k.factorization 2 = r.factorization 2 ∧ k.factorization 2 < (k-r).factorization 2 ∧
    (2*r < k → (k-2*r).factorization 2 = k.factorization 2) := by
  let e := r.factorization 2
  let f := k.factorization 2
  have hkr : 0 < k-r := by omega
  have hk : 0 < k := by omega
  have lo : e ≤ f := (Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mp (hpow ▸ hd)
  have d1 : 2^f ∣ k-r := (Nat.prime_two.pow_dvd_iff_le_factorization hkr.ne').mpr hkval
  have d2 : 2^f ∣ k := Nat.ordProj_dvd k 2
  have dr : 2^f ∣ r := by
    have hh := Nat.dvd_add_iff_right (n:=r) d1
    rw [show k-r+r = k by omega] at hh
    exact hh.mpr d2
  have fe : f = e := Nat.le_antisymm ((Nat.prime_two.pow_dvd_iff_le_factorization hr.ne').mp dr) lo
  have dkr : r ∣ k-r := Nat.dvd_sub hd (dvd_refl r)
  have neq := val_ne_at_ruler_jump hr hkr (hpow ▸ dkr)
  rw [show k-r+r=k by omega] at neq
  refine ⟨fe,by omega,?_⟩
  intro hbig
  have hn : 0 < k-2*r := by omega
  have hnn : r ∣ k-2*r := Nat.dvd_sub hd (dvd_mul_left r 2)
  have dlow : e ≤ (k-2*r).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (hpow ▸ hnn)
  have dnoi : ¬2^(e+1) ∣ k := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hk.ne']; change ¬ e+1 ≤ f; omega
  have dhigh : ¬2^(e+1) ∣ k-2*r := by
    intro h
    apply dnoi
    rw [← Nat.sub_add_cancel (show 2*r ≤ k by omega)]
    apply dvd_add h
    rw [pow_succ, ← hpow, Nat.mul_comm]
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hn.ne'] at dhigh
  change _ = f
  omega

private theorem back_clean (F : ℕ → List ℕ) (free : ∀ e, 1 ∉ F e) (k : ℕ) :
    ∀ d ∈ chunksBack F k, 1 ∉ d := by
  induction k with
  | zero => simp [chunksBack]
  | succ k ih => simpa [chunksBack,free] using ih

/-- At the end of any complete chunk, no reversed period occurs twice.
The strict length order makes matching payloads identify the ruler levels. -/
theorem no_square_at_completed_chunk (F : ℕ → List ℕ)
    (strict : StrictMono (fun e => (F e).length)) (nonempty : ∀ e, F e ≠ [])
    (free : ∀ e, 1 ∉ F e) (weak : ∀ e (v : List ℕ), v ≠ [] → ¬ v++v <+: (F e).reverse)
    (k : ℕ) (y : List ℕ) (hy : y ≠ []) : ¬ y++y <+: markedWord (chunksBack F k) := by
  intro sq
  cases k with
  | zero => simp [chunksBack,markedWord,hy] at sq
  | succ k =>
    let n := k+1
    let d := (F (n.factorization 2)).reverse
    change y++y <+: markedWord (d::chunksBack F k) at sq
    by_cases hy1 : 1 ∈ y
    · obtain ⟨m,z,rest,htail,_,hz,hpre⟩ := marked_square_alignment d _ y (back_clean F free n)
        (by simp [d,nonempty]) hy1 sq
      let r := m.length+1
      have hr : 0 < r := by dsimp [r]; omega
      have he : chunksBack F n = d::(m++(z++d)::(m++rest)) := congrArg (List.cons d) htail
      have hl : n = 2*r+rest.length := by
        have h := congrArg List.length he
        simp [back_length] at h
        dsimp [r]; omega
      have hinj : Function.Injective F := fun a b h => strict.injective (congrArg List.length h)
      obtain ⟨hpow,hd⟩ := aligned_ruler_gap F hinj n d (z++d) m rest he
      have hm := middle_equality d (z++d) m rest
      rw [← he, back_read F (show m.length+1 < n by change r<n; omega)] at hm
      have eqm : (F ((n-r).factorization 2)).reverse = z++d := Option.some.inj hm
      have lm := congrArg List.length eqm
      simp only [List.length_reverse,List.length_append] at lm
      have ld : d.length = (F (n.factorization 2)).length := List.length_reverse
      have order : n.factorization 2 ≤ (n-r).factorization 2 := by
        by_contra! bad
        have h := strict bad
        change (F ((n-r).factorization 2)).length < (F (n.factorization 2)).length at h
        omega
      obtain ⟨_,hgap,hlast⟩ := val_gap_at_alignment hr (by omega) hpow hd order
      have hzne : z ≠ [] := by
        intro h
        have rise := strict hgap
        change (F (n.factorization 2)).length < (F ((n-r).factorization 2)).length at rise
        simp [h,ld] at lm
        omega
      cases rest with
      | nil => simp [markedWord,hzne] at hpre
      | cons c cs =>
        have hbig : 2*r < n := by simp at hl; omega
        have hfirst := first_remainder d (z++d) c m cs
        rw [← he, back_read F hbig, hlast hbig] at hfirst
        have eqc : d = c := Option.some.inj hfirst
        subst c
        have before : z <+: d := prefix_before_delimiter hz d (1::markedWord cs)
          (by simpa [markedWord,List.append_assoc] using hpre)
        obtain ⟨t,ht⟩ := before
        apply weak ((n-r).factorization 2) z hzne
        exact ⟨t,by simp [eqm,← ht,List.append_assoc]⟩
    · apply weak (n.factorization 2) y hy
      exact prefix_before_delimiter (d:=1) (by simp [hy1]) d (1::markedWord (chunksBack F k))
        (by simpa [markedWord,List.append_assoc] using sq)

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem marked_append (as bs : List (List ℕ)) :
    markedWord (as++bs) = markedWord as ++ markedWord bs := by
  induction as with
  | nil => simp [markedWord]
  | cons a as ih => simp [markedWord,ih,List.append_assoc]

/-- A prefix ending halfway through the final marker of a complete chunk list
always continues with the second marker. -/
private theorem finish_marker (as bs : List (List ℕ)) (u : List ℕ)
    (ha : ∀ a ∈ as, 1 ∉ a) (hb : ∀ b ∈ bs, 1 ∉ b)
    (hu : u++[1] = markedWord as) (hp : u <+: markedWord bs) :
    u++[1] <+: markedWord bs := by
  rcases as.eq_nil_or_concat' with h | ⟨p,a,rfl⟩
  · simp [h,markedWord] at hu
  have hpair : u++[1] = (markedWord p ++ a ++ [1]) ++ [1] := by
    simpa [marked_append,markedWord,List.append_assoc] using hu
  have hua : u = markedWord p ++ a ++ [1] := (List.append_singleton_inj.mp hpair).1
  have hpc : markedWord p ++ (a++[1]) <+: markedWord bs := by
    simpa [hua,List.append_assoc] using hp
  obtain ⟨rs,hbs,hpre⟩ := read_whole_markers p bs _ (by aesop) hb hpc
  cases rs with
  | nil => simp [markedWord] at hpre
  | cons b rs =>
    obtain ⟨tail,hp'⟩ := hpre
    have ht := congrArg (List.takeWhile (· != 1)) hp'
    have aa := ha a (by simp)
    have bb := hb b (by simp [hbs])
    have eq : a = b := by
      simpa only [markedWord,List.append_assoc,List.cons_append,List.nil_append,
        take_delimited _ _ _ aa,take_delimited _ _ _ bb] using ht
    subst b
    exact ⟨markedWord rs,by simp [hua,hbs,marked_append,markedWord,List.append_assoc]⟩

/-- A square starting with the isolated marker in the reversed word rotates
by one symbol into a square at the full chunk boundary. -/
theorem rotate_second_marker (d : List ℕ) (ds : List (List ℕ)) (y : List ℕ)
    (clean : ∀ c ∈ d::ds, 1 ∉ c) (hd : d ≠ []) (hy : y ≠ [])
    (sq : y++y <+: 1::markedWord (d::ds)) :
    ∃ v : List ℕ, v ≠ [] ∧ v++v <+: markedWord (d::ds) := by
  obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil hy
  change a::(u++(a::u)) <+: 1::markedWord (d::ds) at sq
  obtain ⟨ha,hs⟩ := List.cons_prefix_cons.mp sq
  subst a
  obtain ⟨c,e,hd0⟩ := List.exists_cons_of_ne_nil hd
  have hc : c ≠ 1 := by
    intro h
    exact clean d (by simp) (by simp [hd0,h])
  have hu : u ≠ [] := by
    intro emp
    have hh : [1] <+: c::(e++[1,1]++markedWord ds) := by
      simpa [emp,hd0,markedWord,List.append_assoc] using hs
    exact hc (List.cons_prefix_cons.mp hh).1.symm
  obtain ⟨b,w,hu'⟩ := List.exists_cons_of_ne_nil hu
  have hb : b ≠ 1 := by
    have h' : b :: (w++(1::u)) <+: c :: (e++[1,1]++markedWord ds) := by
      simpa only [hu',hd0,markedWord,List.cons_append,List.append_assoc,List.nil_append] using hs
    exact (List.cons_prefix_cons.mp h').1 ▸ hc
  have hsplit : (u++[1]) ++ b::w <+: markedWord (d::ds) := by
    simpa only [←hu',List.append_assoc,List.cons_append,List.nil_append] using hs
  obtain ⟨as,bs,z,hds,hhh,hz,hmore⟩ := read_marked_word _ clean _ b w hb hsplit
  have hz0 : z = [] := by
    rcases z.eq_nil_or_concat' with h | ⟨p,a,ha⟩
    · exact h
    have endeq : (u++[1]).getLast? = (markedWord as ++ z).getLast? := congrArg List.getLast? hhh
    have ha1 : a = 1 := by simpa [ha,List.append_assoc] using endeq.symm
    exact (hz (by simp [ha,ha1])).elim
  subst z
  have hwhole : u++[1] = markedWord as := by simpa using hhh
  have hlast : u <+: markedWord bs := by simpa [hu'] using hmore
  have more := finish_marker as bs u (by aesop) (by aesop) hwhole hlast
  obtain ⟨t,ht⟩ := more
  refine ⟨u++[1],by simp, t,?_⟩
  rw [hds,marked_append,←hwhole,←ht,List.append_assoc]

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

/-- A cube containing 1 rotates to two copies immediately followed by 1,
which cannot occur under the original sequence rule. -/
theorem no_raw_cube_containing_one (n : ℕ) (y : List ℕ) (hy : 1 ∈ y) :
    ¬ wordCopies y 3 <:+: gijswijtPrefix n := by
  obtain ⟨a,b,he⟩ := List.append_of_mem hy
  intro h
  apply avoid_repeat_then_small n 2 1 (1::(b++a)) (by simp) (by decide)
  apply List.IsInfix.trans _ h
  exact ⟨a,b,by simp [he,wordCopies,List.append_assoc]⟩

private theorem copies_three_suffix {y : List ℕ} {k : ℕ} (hk : 3 ≤ k) :
    wordCopies y 3 <:+ wordCopies y k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 3 ≤ k
    · exact (ih h).trans (List.suffix_append ..)
    · have e : k = 2 := by omega
      simp [e]

/-- At first disagreement appending an authentic block prefix fails only if
the expected next symbol is 1 and the larger word would instead append 2. -/
theorem first_discrepancy_is_marker (n : ℕ) (B L : List ℕ)
    (hw : B++(1::L) = gijswijtPrefix n)
    (ne : curlingNumberRev (B++(1::L)).reverse ≠ curlingNumberRev (1::L).reverse) :
    curlingNumberRev (1::L).reverse = 1 ∧ curlingNumberRev (B++(1::L)).reverse = 2 := by
  let k := curlingNumberRev (B++(1::L)).reverse
  have mono := curl_suffix_mono (List.suffix_append B (1::L))
  have lo := curl_ge_one (show 1::L ≠ [] by simp)
  have big : curlingNumberRev (1::L).reverse < k := by dsimp [k]; omega
  obtain ⟨y,hy,hs⟩ := (le_curl_iff_suffix (B++(1::L)) (k:=k) (by omega)).mp le_rfl
  have hy1 : 1 ∈ y := by
    by_contra absent
    have after := suffix_past_delimiter 1 B L _ (subword_copies_free 1 y absent k) hs
    have h := (le_curl_iff_suffix (1::L) (k:=k) (by omega)).mpr
      ⟨y,hy,after.trans (show L <:+ 1::L from ⟨[1],rfl⟩)⟩
    omega
  have small : k < 3 := by
    by_contra! large
    have suf := (copies_three_suffix large).trans hs
    rw [hw] at suf
    exact no_raw_cube_containing_one n y hy1 suf.isInfix
  change _ = 1 ∧ k = 2
  omega

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

/-- Either occurrence of 1 in a normalized chunk is part of its initial pair. -/
private theorem cut_inside_one_chunk (w v : List ℕ) (hw : 1 ∉ w)
    (h : v++[1] <+: 1::1::w) : v = [] ∨ v = [1] := by
  cases v with
  | nil => simp
  | cons a t =>
    obtain ⟨ha,ht⟩ := List.cons_prefix_cons.mp h
    subst a
    cases t with
    | nil => simp
    | cons b s =>
      obtain ⟨_,hs⟩ := List.cons_prefix_cons.mp ht
      exact (hw (hs.subset (by simp))).elim

private theorem expansion_reverse (S : ℕ → List ℕ) (k : ℕ) :
    (expansion S k).reverse = markedWord (chunksBack (runningGlue S) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [expansion_succ,List.reverse_append,ih,chunksBack,markedWord,joinChunk,valIndex]
    simp [List.reverse_append,List.append_assoc]

/-- Locate the preceding completed chunks at a marker position. -/
theorem cut_before_one (S : ℕ → List ℕ) (free : ∀ e, 1 ∉ runningGlue S e)
    (k : ℕ) (W : List ℕ) (hw : W++[1] <+: expansion S k) :
    ∃ i < k, W = expansion S i ∨ W = expansion S i ++ [1] := by
  induction k with
  | zero => simp [expansion] at hw
  | succ k ih =>
    have small : expansion S k <+: expansion S (k+1) := expansion_mono S (by omega)
    by_cases short : (W++[1]).length ≤ (expansion S k).length
    · obtain ⟨i,hi,h⟩ := ih (List.prefix_of_prefix_length_le hw small short)
      exact ⟨i,by omega,h⟩
    · have ws := (List.prefix_append W [1]).trans hw
      have ep := List.prefix_of_prefix_length_le small ws (by simp at short; omega)
      obtain ⟨v,hv⟩ := ep
      have cut : v ++ [1] <+: 1::1::runningGlue S (valIndex k) :=
        clear_marker_prefix (expansion S k) (by simpa [←hv,expansion_succ,joinChunk,List.append_assoc] using hw)
      rcases cut_inside_one_chunk _ _ (free _) cut with h | h
      · exact ⟨k,by omega,Or.inl (by simpa [h] using hv.symm)⟩
      · exact ⟨k,by omega,Or.inr (by simpa [h] using hv.symm)⟩

private def extendPayload (F : ℕ → List ℕ) (J : ℕ) (i : ℕ) : List ℕ :=
  if i ≤ J then F i else List.replicate ((F J).length+i) 2 ++ [3]

private theorem extended_weak (w : List ℕ) (free : 3 ∉ w) (y : List ℕ) (hy : y ≠ []) :
    ¬y++y <+: 3::w := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hy
  intro h
  obtain ⟨ha,ht⟩ := List.cons_prefix_cons.mp h
  subst a
  exact free (ht.subset (by simp))

private theorem bounded_no_square (F : ℕ → List ℕ) (J k : ℕ)
    (step : ∀ i < J, (F i).length < (F (i+1)).length)
    (hne : ∀ e ≤ J, F e ≠ []) (hclean : ∀ e ≤ J, 1 ∉ F e)
    (weak : ∀ e ≤ J, ∀ v : List ℕ, v ≠ [] → ¬ v++v <+: (F e).reverse)
    (hk : k < 2^(J+1)) (y : List ℕ) (hy : y ≠ []) :
    ¬y++y <+: markedWord (chunksBack F k) := by
  let E := extendPayload F J
  have estr : StrictMono (fun e => (E e).length) := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i < J
    · simpa [E,extendPayload,show i ≤ J by omega,show i+1 ≤ J by omega] using step i hi
    · by_cases eq : i = J
      · subst i
        simp [E,extendPayload]
      · simp [E,extendPayload,show ¬ i ≤ J by omega,show ¬ i+1 ≤ J by omega]
  have ene : ∀ i, E i ≠ [] := by
    intro i
    by_cases hi : i ≤ J <;> simp [E,extendPayload,hi,hne]
  have efree : ∀ i, 1 ∉ E i := by
    intro i
    by_cases hi : i ≤ J <;> simp [E,extendPayload,hi,hclean]
  have eweak : ∀ i (v : List ℕ), v ≠ [] → ¬v++v <+: (E i).reverse := by
    intro i v hv
    by_cases hi : i ≤ J
    · simpa [E,extendPayload,hi] using weak i hi v hv
    · simpa [E,extendPayload,hi] using
        extended_weak (List.replicate ((F J).length+i) 2) (by simp) v hv
  have eq (n : ℕ) (hn : n ≤ k) : chunksBack E n = chunksBack F n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have pow := (Nat.ordProj_le 2 (show n+1 ≠ 0 by omega)).trans_lt (lt_of_le_of_lt hn hk)
      have valt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp pow
      simp [chunksBack,E,extendPayload,show (n+1).factorization 2 ≤ J by omega,ih (by omega)]
  rw [←eq k le_rfl]
  exact no_square_at_completed_chunk E estr ene efree eweak k y hy

end OMA.S_oeis_a157261
-- Uses Curl.lean. Rotation of a repetition that ends inside a run of twos.
namespace OMA.S_oeis_a157261

theorem copies_rotate (a b : List ℕ) (k : ℕ) :
    wordCopies (b ++ a) k ++ b = b ++ wordCopies (a ++ b) k := by
  induction k with
  | zero => simp [wordCopies]
  | succ k ih =>
    simp only [wordCopies, List.append_assoc] at ih ⊢
    rw [ih]

theorem suffix_power_shift {W p a b : List ℕ} {k : ℕ}
    (h : W ++ b = (p ++ b) ++ wordCopies (a ++ b) k) :
    wordCopies (b ++ a) k <:+ W := by
  refine ⟨p, ?_⟩
  apply (List.append_left_inj b).mp
  rw [List.append_assoc, copies_rotate, h, List.append_assoc]

/-- Away from a multiple of three, a prefix must end in a two. -/
def RunsAligned (W : List ℕ) : Prop :=
  ∀ p, p <+: W → ¬ 3 ∣ p.count 2 → [2] <:+ p

theorem aligned_append_digit {W : List ℕ} {a : ℕ} (h : RunsAligned W)
    (cut : a = 2 ∨ 3 ∣ (W ++ [a]).count 2) : RunsAligned (W ++ [a]) := by
  intro p hp notDiv
  rcases List.prefix_concat_iff.mp hp with rfl | hp
  · rcases cut with rfl | cut
    · exact List.suffix_append .. 
    · contradiction
  · exact h p hp notDiv

/-- A cube that ends at a partial run can be shifted left one place.
The count of twos before its first copy is congruent modulo three to the
total, so that position is preceded by a two. -/
theorem shift_cube_one {W : List ℕ} (align : RunsAligned (W ++ [2]))
    (partialRun : ¬ 3 ∣ (W ++ [2]).count 2)
    (cube : 3 ≤ curlingNumberRev (W ++ [2]).reverse) :
    3 ≤ curlingNumberRev W.reverse := by
  obtain ⟨y, yn, p, hp⟩ := (le_curl_iff_suffix _ (by decide : 0 < 3)).mp cube
  have pc : ¬ 3 ∣ p.count 2 := by
    rw [← hp] at partialRun
    simp only [wordCopies, List.count_append, List.count_nil] at partialRun
    omega
  obtain ⟨q, hq⟩ := align p (hp ▸ List.prefix_append ..) pc
  rcases List.eq_nil_or_concat y with h | ⟨v,a,ha⟩
  · contradiction
  · simp only [List.concat_eq_append] at ha
    subst y
    have ht : p ++ wordCopies (v ++ [a]) 3 =
        (p ++ (v ++ [a]) ++ (v ++ [a]) ++ v) ++ [a] := by simp [wordCopies, List.append_assoc]
    have he := List.append_singleton_inj.mp (ht.symm.trans hp)
    obtain rfl := he.2
    have shifted := suffix_power_shift (k:=3) (W:=W) (p:=q) (a:=v) (b:=[2])
      (by simpa only [hq] using hp.symm)
    exact (le_curl_iff_suffix _ (by decide : 0 < 3)).mpr
      ⟨[2] ++ v, by simp, shifted⟩

/-- The order-two promoted sequence of van de Bult et al. -/
def promotedWord : ℕ → List ℕ
  | 0 => []
  | n+1 => let W := promotedWord n
           W ++ [max 2 (curlingNumberRev W.reverse)]

private theorem complete_count {w : List ℕ} {c : ℕ} (h : CompleteTriples c w) :
    w.count 2 = 3*c := by
  induction h with
  | nil => rfl
  | delimiter x hx _ ih => simp [hx, ih]
  | triple x hx _ ih => simp [hx, ih]; omega

private theorem complete_join {w v : List ℕ} {c d : ℕ}
    (h : CompleteTriples c w) (h' : CompleteTriples d v) : CompleteTriples (d+c) (w++v) := by
  induction h with
  | nil => simpa using h'
  | delimiter x hx _ ih => exact .delimiter x hx ih
  | triple x hx _ ih => exact .triple x hx ih

private def RunState (W : List ℕ) : Prop :=
  ∃ c w r, CompleteTriples c w ∧ W = w ++ List.replicate r 2 ∧ r ≤ 3 ∧ RunsAligned W ∧
    ((r = 1 ∨ r = 2) → curlingNumberRev W.reverse < 3)

private theorem run_step {W : List ℕ} (h : RunState W) :
    RunState (W ++ [max 2 (curlingNumberRev W.reverse)]) := by
  obtain ⟨c,w,r,hw,eq,hr,al,low⟩ := h
  have cnt : W.count 2 = 3*c + r := by simp [eq, complete_count hw]
  let a := max 2 (curlingNumberRev W.reverse)
  change RunState (W ++ [a])
  by_cases ht : a = 2
  · rw [ht]
    have prev : curlingNumberRev W.reverse < 3 := by dsimp [a] at ht; omega
    have notFull : r ≠ 3 := by
      rintro rfl
      have suf : wordCopies [2] 3 <:+ W := eq ▸ List.suffix_append ..
      have := (le_curl_iff_suffix W (by decide : 0 < 3)).mpr ⟨[2], by decide, suf⟩
      omega
    have al' := aligned_append_digit (a:=2) al (Or.inl rfl)
    refine ⟨c,w,r+1,hw,?_,by omega,al',?_⟩
    · rw [eq, List.replicate_succ', List.append_assoc]
    · intro partialRun
      have res : ¬ 3 ∣ (W ++ [2]).count 2 := by simp [cnt]; omega
      have := shift_cube_one al' res
      omega
  · have high : 3 ≤ curlingNumberRev W.reverse := by dsimp [a] at ht; omega
    have phase : r = 0 ∨ r = 3 := by
      by_contra! hn
      have := low (by omega)
      omega
    have aligned : RunsAligned (W ++ [a]) := by
      apply aligned_append_digit al (Or.inr ?_)
      rcases phase with rfl | rfl <;> simp [cnt,ht]
    rcases phase with rfl | rfl
    · refine ⟨0+c,W++[a],0,?_,by simp,by decide,aligned,by omega⟩
      simp at eq
      rw [eq]
      exact complete_join hw (.delimiter a ht .nil)
    · refine ⟨1+c,W++[a],0,?_,by simp,by decide,aligned,by omega⟩
      rw [eq, List.append_assoc]
      exact complete_join hw (.triple a ht .nil)

private theorem promoted_state (n : ℕ) : RunState (promotedWord n) := by
  induction n with
  | zero =>
    refine ⟨0,[],0,.nil,rfl,by decide,?_,by omega⟩
    intro p hp hn
    have : p = [] := by simpa [promotedWord] using hp
    simp [this] at hn
  | succ n ih => exact run_step ih

/-- Every promoted order-two prefix fits inside a word of complete triples.
No block theorem for the second level is required. -/
theorem promoted_complete_extension (n : ℕ) :
    ∃ c w, CompleteTriples c w ∧ promotedWord n <+: w := by
  obtain ⟨c,w,r,hw,eq,hr,_,_⟩ := promoted_state n
  refine ⟨1+c,w ++ [2,2,2,3],complete_join hw (.triple 3 (by decide) .nil),?_⟩
  refine ⟨List.replicate (3-r) 2 ++ [3], ?_⟩
  rw [eq]
  rw [List.append_assoc, ← List.append_assoc (List.replicate r 2)]
  rw [List.replicate_append_replicate, Nat.add_sub_of_le hr]
  rfl

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem promoted_no_one (n : ℕ) : 1 ∉ promotedWord n := by
  induction n with
  | zero => simp [promotedWord]
  | succ n ih =>
    simp only [promotedWord, List.mem_append, List.mem_singleton, not_or]
    exact ⟨ih, by omega⟩

/-- Only first-order blocks and their glue link to the promoted recurrence
are needed. The promoted runs were proved from the recurrence itself. -/
theorem refute_of_first_level (S : ℕ → List ℕ)
    (glueLink : ∀ e, ∃ n, runningGlue S (e+1) <+: promotedWord n)
    (blockPrefix : ∀ j, ∃ n, gluedBlock S j <+: gijswijtPrefix n) :
    ¬ (¬ a157261.IsMultiplicative) := by
  have hs : 1 ∉ S 0 := by
    obtain ⟨n,h⟩ := glueLink 0
    intro hm
    exact promoted_no_one n (h.subset (by simp [runningGlue, hm]))
  refine refute_of_level_two_structure S (first_glue_of_block_prefix S hs blockPrefix)
    ?_ (no_double_of_no_221 S blockPrefix gijswijt_avoids_221) blockPrefix
  intro e
  obtain ⟨n,h⟩ := glueLink e
  obtain ⟨c,w,hw,pre⟩ := promoted_complete_extension n
  exact ⟨c,w,hw,h.trans pre⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem factor_has_period {u w : List ℕ} {p : ℕ}
    (per : w.HasPeriod p) (h : u <:+: w) : u.HasPeriod p := by
  obtain ⟨s,t,rfl⟩ := h
  exact per.factor

private theorem square_of_period {w : List ℕ} {p : ℕ}
    (hp : 0 < p) (twice : 2*p ≤ w.length) (per : w.HasPeriod p) :
    2 ≤ curlingNumberRev w.reverse := by
  let t := w.drop (w.length - 2*p)
  have suf : t <:+ w := List.drop_suffix .. 
  have tl : t.length = 2*p := by dsimp [t]; rw [List.length_drop]; omega
  have hper := factor_has_period per suf.isInfix
  have eq := List.prefix_iff_eq_take.mp (hper.drop_prefix p)
  have dl : (t.drop p).length = p := by rw [List.length_drop, tl]; omega
  rw [dl] at eq
  have ne : t.take p ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take, tl]; omega
  apply (le_curl_iff_suffix _ (by decide : 0 < 2)).mpr
  refine ⟨t.take p, ne, ?_⟩
  have he : wordCopies (t.take p) 2 = t := by
    simp only [wordCopies, List.append_nil]
    calc
      t.take p ++ t.take p = t.take p ++ t.drop p := by rw [eq]
      _ = t := List.take_append_drop ..
  simpa only [he] using suf

private theorem power_period_two (w : List ℕ) : (w++w).HasPeriod w.length := by
  simp [List.HasPeriod, ← List.append_assoc]
private theorem power_period_three (w : List ℕ) : (wordCopies w 3).HasPeriod w.length := by
  simp only [wordCopies, List.HasPeriod, List.append_nil]
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  exact ⟨w, by simp [List.append_assoc]⟩

/-- Doubling a word with curling number one yields a word of curling number
exactly two. The long-overlap case uses the difference-of-periods step in
Štěpán Holub's formalization of the Fine–Wilf periodicity lemma. -/
theorem curl_double_of_one {w : List ℕ} (one : curlingNumberRev w.reverse = 1) :
    curlingNumberRev (w++w).reverse = 2 := by
  have wn : w ≠ [] := by rintro rfl; simp [curlingNumberRev] at one
  have low : 2 ≤ curlingNumberRev (w++w).reverse :=
    (le_curl_iff_suffix _ (by decide)).mpr ⟨w, wn, by simp [wordCopies]⟩
  by_contra bad
  have three : 3 ≤ curlingNumberRev (w++w).reverse := by omega
  obtain ⟨y,yn,suf⟩ := (le_curl_iff_suffix _ (by decide : 0 < 3)).mp three
  let C := wordCopies y 3
  have clen : C.length = 3*y.length := by simp [C,wordCopies]; omega
  have qpos := List.length_pos_iff.mpr yn
  have bounded := suf.length_le
  change C.length ≤ (w++w).length at bounded
  rw [clen, List.length_append] at bounded
  have yp : C.HasPeriod y.length := power_period_three y
  have wp : C.HasPeriod w.length := factor_has_period (power_period_two w) suf.isInfix
  have ws : w <:+ w++w := List.suffix_append ..
  have sq : wordCopies y 2 <:+ C := List.suffix_append y _
  have sqLen : (wordCopies y 2).length = 2*y.length := by simp [wordCopies]; omega
  by_cases short : 2*y.length ≤ w.length
  · have small : wordCopies y 2 <:+ w :=
      List.suffix_of_suffix_length_le (sq.trans suf) ws (by omega)
    have := (le_curl_iff_suffix w (by decide : 0 < 2)).mpr ⟨y,yn,small⟩
    omega
  · let p := w.length - y.length
    have diff : p + y.length = w.length := by dsimp [p]; omega
    have per := List.HasPeriod.drop_of_hasPeriod_add (q:=y.length) (k:=p) yp (by simpa only [diff] using wp)
    have tail := (List.drop_suffix y.length C).trans suf
    have inside : w <:+ C.drop y.length :=
      List.suffix_of_suffix_length_le ws tail (by rw [List.length_drop, clen]; omega)
    have perW := factor_has_period per inside.isInfix
    have := square_of_period (w:=w) (p:=p) (by dsimp [p]; omega)
      (by dsimp [p]; omega) perW
    omega

end OMA.S_oeis_a157261
-- First step of Corollary 3.4, van de Bult et al.
namespace OMA.S_oeis_a157261

theorem curl_after_new_symbol (w : List ℕ) (x : ℕ) (fresh : x ∉ w) :
    curlingNumberRev (w ++ [x]).reverse = 1 := by
  have few : (w ++ x :: []).count x < 2 := by simp [List.count_eq_zero_of_not_mem fresh]
  have cut := curl_cut_at_delimiter w [] x 2 few
  have upper : ¬ 2 ≤ curlingNumberRev (w ++ [x]).reverse := by
    intro h
    have := cut.mp h
    simp [curlingNumberRev] at this
  have lower := curl_ge_one (u:=w ++ [x]) (by simp)
  omega

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem raw_size (n : ℕ) : (gijswijtPrefix n).length = n := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih => rw [word_next, List.length_append, ih]; rfl

private theorem raw_prefix_at_length {u : List ℕ} {n : ℕ} (h : u <+: gijswijtPrefix n) :
    u = gijswijtPrefix u.length := by
  have len := h.length_le
  rw [raw_size] at len
  exact (List.prefix_of_prefix_length_le h (raw_prefix_mono len) (by rw [raw_size])).eq_of_length
    (by rw [raw_size])

private theorem raw_next_value {u : List ℕ} {x n : ℕ}
    (hu : u ≠ []) (pre : u ++ [x] <+: gijswijtPrefix n) :
    curlingNumberRev u.reverse = x := by
  have base := raw_prefix_at_length ((List.prefix_append u [x]).trans pre)
  have full := raw_prefix_at_length pre
  have pos := List.length_pos_iff.mpr hu
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [List.length_append, hm] at full
  rw [hm] at base
  change u ++ [x] = gijswijtPrefix (m+2) at full
  rw [word_next, ← base] at full
  exact (List.append_singleton_inj.mp full).2.symm

private theorem block_curl_one (S : ℕ → List ℕ)
    (raw : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N) (j : ℕ) :
    curlingNumberRev (gluedBlock S j).reverse = 1 := by
  obtain ⟨q,hq⟩ := block_begins_one S j
  obtain ⟨N,hN⟩ := raw (j+1)
  apply raw_next_value (n:=N) (by simp [hq])
  apply List.IsPrefix.trans _ hN
  refine ⟨q ++ S j, ?_⟩
  simp [gluedBlock,hq,List.append_assoc]

private theorem derive_glue_link (S : ℕ → List ℕ) (j n : ℕ)
    (hn : ∀ i < j, S i ≠ []) (hs : ∀ i, 1 ∉ S i)
    (raw : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N)
    (prev : runningGlue S j = promotedWord n) :
    runningGlue S (j+1) = promotedWord (n+(S j).length) := by
  let B := gluedBlock S j
  let T := runningGlue S j
  have c1 : curlingNumberRev B.reverse = 1 := block_curl_one S raw j
  obtain ⟨q,hq⟩ := glue_ends_block S j
  have suf : T <:+ B := ⟨q,hq.symm⟩
  have tlow := curl_suffix_mono suf
  have bn : B ≠ [] := by rintro h; rw [h] at c1; contradiction
  obtain ⟨N,hN⟩ := raw (j+1)
  suffices lift : ∀ v : List ℕ, v <+: S j → T ++ v = promotedWord (n+v.length) by
    exact lift _ (List.prefix_refl _)
  intro v
  induction v using List.reverseRecOn with
  | nil => intro _; simpa [T] using prev
  | append_singleton v x ih =>
    intro h
    obtain ⟨rest,he⟩ := show ∃ t, (v ++ [x]) ++ t = S j from h
    have hp : v <+: S j := (List.prefix_append v [x]).trans h
    have last : (wordCopies B 2 ++ v) ++ [x] <+: gijswijtPrefix N := by
      apply List.IsPrefix.trans _ hN
      refine ⟨rest, ?_⟩
      change _ = (B ++ B) ++ S j
      rw [← he]; simp [wordCopies,List.append_assoc]
    have xval := raw_next_value (by simp [wordCopies,bn]) last
    have xne : x ≠ 1 := by
      intro ex
      exact hs j (h.subset (by simp [ex]))
    have want : max 2 (curlingNumberRev (T++v).reverse) = x := by
      by_cases nilv : v = []
      · subst v
        simp [wordCopies] at xval
        have double := curl_double_of_one c1
        simp only [List.reverse_append] at double
        simp only [List.append_nil]
        omega
      · have vf : 1 ∉ v := fun h1 => hs j (hp.subset h1)
        have eq := curl_during_glue S j hn (fun i _ => hs i) v nilv vf
        change curlingNumberRev (wordCopies B 2 ++ v).reverse = curlingNumberRev (T++v).reverse at eq
        have lb : 1 ≤ curlingNumberRev (T++v).reverse := curl_ge_one (by simp [nilv])
        omega
    rw [List.length_append]
    change T ++ (v ++ [x]) = promotedWord ((n + (v.length+1)))
    rw [← Nat.add_assoc, promotedWord, ← ih hp, want, List.append_assoc]

theorem refute_of_raw_glue_blocks (S : ℕ → List ℕ)
    (hn : ∀ i, S i ≠ []) (hs : ∀ i, 1 ∉ S i)
    (raw : ∀ j, ∃ N, gluedBlock S j <+: gijswijtPrefix N) :
    ¬ (¬ a157261.IsMultiplicative) := by
  have link (j : ℕ) : ∃ n, runningGlue S j = promotedWord n := by
    induction j with
    | zero => exact ⟨1, rfl⟩
    | succ j ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨_, derive_glue_link S j n (fun i _ => hn i) hs raw h⟩
  apply refute_of_first_level S _ raw
  intro e
  obtain ⟨n,h⟩ := link (e+1)
  exact ⟨n, h ▸ List.prefix_refl _⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

def rawCurl (n : ℕ) := curlingNumberRev (gijswijtPrefix n).reverse

private theorem positive_step (n : ℕ) (hn : 0 < n) :
    gijswijtPrefix (n+1) = gijswijtPrefix n ++ [rawCurl n] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact word_next i

def ReturnsToOne : Prop := ∀ start : ℕ, ∃ t : ℕ, rawCurl (start+t) = 1

/-- Corollary 3.4 of van de Bult et al.: visiting infinitely many distinct
symbols precludes a final infinite glue string. -/
theorem returns_of_infinite_alphabet
    (fresh : ∀ w : List ℕ, ∃ n x, x ∈ gijswijtPrefix n ∧ x ∉ w) : ReturnsToOne := by
  intro start
  by_contra! no
  let b := start+1
  have stable (t : ℕ) : gijswijtPrefix (b+t) ⊆ gijswijtPrefix b := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, positive_step _ (by dsimp [b]; omega)]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih hx
      · have eq := List.mem_singleton.mp hx
        subst x
        apply ih
        by_contra newly
        have cv := curl_after_new_symbol _ _ newly
        have hn := no (t+2)
        have he : start + (t+2) = (b+t)+1 := by dsimp [b]; omega
        rw [he] at hn
        change curlingNumberRev (gijswijtPrefix (b+t+1)).reverse ≠ 1 at hn
        rw [positive_step _ (by dsimp [b]; omega)] at hn
        contradiction
  obtain ⟨n,x,hx,hn⟩ := fresh (gijswijtPrefix b)
  apply hn
  by_cases le : n ≤ b
  · exact (raw_prefix_mono le).subset hx
  · have h := stable (n-b)
    apply h
    simpa [Nat.add_sub_of_le (by omega : b ≤ n)] using hx

private def rawTail (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 => rawTail b t ++ [rawCurl (b+t)]

private theorem tail_app (b t : ℕ) (hb : 0 < b) :
    gijswijtPrefix b ++ rawTail b t = gijswijtPrefix (b+t) := by
  induction t with
  | zero => simp [rawTail]
  | succ t ih =>
    rw [rawTail, ← List.append_assoc, ih, ← Nat.add_assoc, positive_step (b+t) (by omega)]

private theorem tail_size (b t : ℕ) : (rawTail b t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rawTail,ih]

private theorem tail_free (b t : ℕ) (h : ∀ i < t, rawCurl (b+i) ≠ 1) :
    1 ∉ rawTail b t := by
  induction t with
  | zero => simp [rawTail]
  | succ t ih =>
    simpa [rawTail] using And.intro (ih (fun i hi => h i (by omega))) (Ne.symm (h t (by omega)))

noncomputable def gap (ret : ReturnsToOne) (n : ℕ) := Nat.find (ret n)
noncomputable def blockEnd (ret : ReturnsToOne) : ℕ → ℕ
  | 0 => 3
  | j+1 => let b := 2 * blockEnd ret j; b + gap ret b

private theorem end_pos (ret : ReturnsToOne) (j : ℕ) : 0 < blockEnd ret j := by
  induction j with
  | zero => exact (by decide : 0 < 3)
  | succ j ih => simp only [blockEnd]; omega

private theorem end_curl (ret : ReturnsToOne) (j : ℕ) : rawCurl (blockEnd ret j) = 1 := by
  cases j with
  | zero => rfl
  | succ j => exact Nat.find_spec (ret _)

noncomputable def firstOrderGlue (ret : ReturnsToOne) (j : ℕ) :=
  let b := 2*blockEnd ret j
  rawTail b (gap ret b)

theorem refute_of_returns_and_duplication (ret : ReturnsToOne)
    (dup : ∀ j, gijswijtPrefix (2*blockEnd ret j) =
      gijswijtPrefix (blockEnd ret j) ++ gijswijtPrefix (blockEnd ret j)) :
    ¬ (¬ a157261.IsMultiplicative) := by
  let S := firstOrderGlue ret
  have positive (j : ℕ) : 0 < 2*blockEnd ret j := by have := end_pos ret j; omega
  have blocks (j : ℕ) : gluedBlock S j = gijswijtPrefix (blockEnd ret j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [gluedBlock, ih, ← dup]
      exact tail_app _ _ (positive j)
  apply refute_of_raw_glue_blocks S
  · intro j he
    have zero := congrArg List.length he
    change (rawTail _ _).length = 0 at zero
    rw [tail_size] at zero
    have endC := Nat.find_spec (ret (2*blockEnd ret j))
    change rawCurl (2*blockEnd ret j + gap ret _) = 1 at endC
    rw [zero, Nat.add_zero] at endC
    have cc := curl_double_of_one (end_curl ret j)
    change curlingNumberRev (gijswijtPrefix _).reverse = 1 at endC
    rw [dup] at endC
    omega
  · intro j
    apply tail_free
    intro i hi
    exact Nat.find_min (ret _) hi
  · intro j
    exact ⟨blockEnd ret j, (blocks j) ▸ List.prefix_refl _⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem weak_at_marker (S : ℕ → List ℕ) (j : ℕ)
    (step : ∀ i < j, (runningGlue S i).length < (runningGlue S (i+1)).length)
    (hne : ∀ e ≤ j, runningGlue S e ≠ []) (hc : ∀ e, 1 ∉ runningGlue S e)
    (weak : ∀ e ≤ j, ∀ v : List ℕ, v ≠ [] → ¬ v++v <+: (runningGlue S e).reverse)
    (W : List ℕ) (present : W++[1] <+: expansion S (2^(j+1))) :
    ¬ 2 ≤ curlingNumberRev W.reverse := by
  intro big
  obtain ⟨y,hy,sq⟩ := (le_curlingNumberRev_iff W.reverse (k:=2) (by decide)).mp big
  have square : y++y <+: W.reverse := by simpa [wordCopies] using sq
  obtain ⟨k,hk,cut⟩ := cut_before_one S hc _ W present
  have no := bounded_no_square (runningGlue S) j k step hne (fun e _ => hc e) weak hk
  rcases cut with h | h
  · rw [h,expansion_reverse] at square
    exact no y hy square
  · rw [h, List.reverse_append,expansion_reverse] at square
    cases k with
    | zero =>
      have len := square.length_le
      have pos := List.length_pos_iff.mpr hy
      simp [chunksBack,markedWord] at len
      omega
    | succ k =>
      obtain ⟨v,hv,p⟩ := rotate_second_marker _ _ y (back_clean (runningGlue S) hc (k+1))
        (by
          have ord := (Nat.ordProj_le 2 (show k+1≠0 by omega)).trans_lt hk
          have vl := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ord
          simpa using hne ((k+1).factorization 2) (by omega)) hy square
      exact no v hv p

private theorem duplicate_if_marker_weak (b : ℕ) (hb : 0 < b) (hc : rawCurl b = 1)
    (marker : ∀ W : List ℕ, W++[1] <+: gijswijtPrefix b ++ gijswijtPrefix b →
      ¬2 ≤ curlingNumberRev W.reverse) :
    gijswijtPrefix (2*b) = gijswijtPrefix b ++ gijswijtPrefix b := by
  let B := gijswijtPrefix b
  have agrees (t : ℕ) (ht : t ≤ b) : gijswijtPrefix (b+t) = B++gijswijtPrefix t := by
    induction t with
    | zero => simp [B,gijswijtPrefix,gijswijtPrefixRev]
    | succ t ih =>
      have prev := ih (by omega)
      by_cases tz : t=0
      · subst t
        rw [positive_step b hb,hc]
        rfl
      · let L := gijswijtPrefix t
        have Lpre : [1] <+: L := raw_prefix_mono (m:=1) (by omega)
        obtain ⟨ls,hls⟩ := Lpre
        have lrep : 1::ls = L := hls
        have hBl : B++(1::ls) = gijswijtPrefix (b+t) := by rw [lrep]; exact prev.symm
        have same : rawCurl (b+t) = rawCurl t := by
          by_contra neq
          have wrong : curlingNumberRev (B++(1::ls)).reverse ≠ curlingNumberRev (1::ls).reverse := by
            rw [hBl,lrep]
            exact neq
          obtain ⟨small,big⟩ := first_discrepancy_is_marker (b+t) B ls hBl wrong
          have next := positive_step t (by omega)
          have old : rawCurl t = 1 := by simpa only [lrep,L,rawCurl] using small
          rw [old] at next
          have pre : B++gijswijtPrefix (t+1) <+: B++B :=
            List.prefix_append_right_inj B |>.mpr (raw_prefix_mono ht)
          have bad := marker (B++(1::ls)) (by
            simpa only [lrep,L,next,List.append_assoc] using pre)
          omega
        rw [←Nat.add_assoc,positive_step (b+t) (by omega),positive_step t (by omega),prev,same,List.append_assoc]
  simpa [two_mul,B] using agrees b le_rfl

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem run_suffix (S : ℕ → List ℕ) (i : ℕ) :
    runningGlue S i <:+ gluedBlock S i := by
  induction i with
  | zero => exact ⟨[1,1],rfl⟩
  | succ i ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨gluedBlock S i ++ p,by simp [gluedBlock,runningGlue,←hp,List.append_assoc]⟩

private theorem duplicate_stage (ret : ReturnsToOne) (j : ℕ)
    (authentic : ∀ i ≤ j, gluedBlock (firstOrderGlue ret) i = gijswijtPrefix (blockEnd ret i))
    (positive : ∀ i < j, firstOrderGlue ret i ≠ []) :
    gijswijtPrefix (2*blockEnd ret j) = gijswijtPrefix (blockEnd ret j) ++
      gijswijtPrefix (blockEnd ret j) := by
  let S := firstOrderGlue ret
  have free (i : ℕ) : 1 ∉ S i :=
    tail_free _ _ (fun a ha => Nat.find_min (ret _) ha)
  have nonempty (i : ℕ) : runningGlue S i ≠ [] := by
    induction i with
    | zero => simp [runningGlue]
    | succ i ih => simp [runningGlue,ih]
  apply duplicate_if_marker_weak _ (end_pos ret j) (end_curl ret j)
  intro W hW
  apply weak_at_marker S j
  · intro i hi
    simpa only [runningGlue,List.length_append,lt_add_iff_pos_right] using List.length_pos_iff.mpr (positive i hi)
  · exact fun e _ => nonempty e
  · exact fun e => runningGlue_no_one_upto S e (fun i _ => free i)
  · intro e he v ne sq
    have bound := curl_suffix_mono (run_suffix S e)
    have ce := end_curl ret e
    change curlingNumberRev (gijswijtPrefix _).reverse = 1 at ce
    rw [←authentic e he] at ce
    change curlingNumberRev (gluedBlock S e).reverse = 1 at ce
    have big := (le_curlingNumberRev_iff (runningGlue S e).reverse (k:=2) (by decide)).mpr
      ⟨v,ne,by simpa [wordCopies] using sq⟩
    omega
  · change W++[1] <+: ((List.range (2^(j+1))).map valIndex).flatMap (joinChunk (runningGlue S))
    rw [←finite_word_from_valuation]
    apply hW.trans
    change _ <+: gluedBlock S j ++ gluedBlock S j ++ S j
    rw [authentic j le_rfl]
    exact List.prefix_append ..

/-- Every designated raw block duplicates, provided each first return exists.
The proof of duplication itself uses only the earlier finite returns. -/
theorem first_order_duplication (ret : ReturnsToOne) (j : ℕ) :
    gijswijtPrefix (2*blockEnd ret j) = gijswijtPrefix (blockEnd ret j) ++
      gijswijtPrefix (blockEnd ret j) := by
  let S := firstOrderGlue ret
  have history (j : ℕ) : (∀ i ≤ j, gluedBlock S i = gijswijtPrefix (blockEnd ret i)) ∧
      ∀ i < j, S i ≠ [] := by
    induction j with
    | zero =>
      refine ⟨?_,by omega⟩
      intro i hi
      have e : i = 0 := by omega
      subst i
      rfl
    | succ j ih =>
      obtain ⟨auth,pos⟩ := ih
      have dup := duplicate_stage ret j auth pos
      have newpos : S j ≠ [] := by
        intro he
        have empty := congrArg List.length he
        change (rawTail _ _).length = 0 at empty
        rw [tail_size] at empty
        have one := Nat.find_spec (ret (2*blockEnd ret j))
        change rawCurl (2*blockEnd ret j + gap ret _) = 1 at one
        rw [empty,Nat.add_zero] at one
        have two := curl_double_of_one (end_curl ret j)
        change curlingNumberRev (gijswijtPrefix _).reverse = 1 at one
        rw [dup] at one
        omega
      have next : gluedBlock S (j+1) = gijswijtPrefix (blockEnd ret (j+1)) := by
        rw [gluedBlock,auth j le_rfl,←dup]
        exact tail_app _ _ (by have := end_pos ret j; omega)
      refine ⟨?_,?_⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le hi with old | eq
        · exact auth i (by omega)
        · simpa [eq] using next
      · intro i hi
        by_cases old : i < j
        · exact pos i old
        · have eq : i=j := by omega
          simpa [eq] using newpos
  exact duplicate_stage ret j (history j).1 (history j).2

theorem refute_of_returns_alone (ret : ReturnsToOne) : ¬(¬ a157261.IsMultiplicative) :=
  refute_of_returns_and_duplication ret (first_order_duplication ret)

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

/-- For radix b ≥ 3 there are at least two interior junctions. A b-fold
periodic array of chunks cannot have all those junctions equal, dominate the
terminal level, and agree throughout every other column. P is any first
power of the radix that does not divide the chunk period r. -/
theorem no_ruler_array_of_three (b r n P : ℕ) (hb : 3 ≤ b) (hr : 0 < r) (hP : 0 < P)
    (small : P ≤ b*r) (nonperiod : ¬ P ∣ r)
    (inner : ∀ i, 0 < i → i < r → ∀ q, q < b → (P ∣ n+q*r+i ↔ P ∣ n+i))
    (middle : ∀ q, 0 < q → q < b → (P ∣ n+q*r ↔ P ∣ n+r))
    (edge : P ∣ n+b*r → P ∣ n+r) : False := by
  let t := P-n%P
  have hmod := Nat.mod_lt n hP
  have ht : 0 < t := by dsimp [t]; omega
  have ht' : t ≤ b*r := by dsimp [t]; omega
  have d : P ∣ n+t := by
    refine ⟨n/P+1,?_⟩
    have h := Nat.mod_add_div n P
    dsimp [t]; rw [Nat.mul_add,Nat.mul_one]; omega
  let q := (t-1)/r
  let i := (t-1)%r+1
  have hre : n+t=n+q*r+i := by
    have h := Nat.mod_add_div (t-1) r
    dsimp [q,i]; rw [Nat.mul_comm ((t-1)/r)]; omega
  have bound : q < b := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
  have ii : 0 < i := by dsimp [i]; omega
  have ir : i ≤ r := by have := Nat.mod_lt (t-1) hr; dsimp [i]; omega
  have divide {a : ℕ} (left : P ∣ a) (right : P ∣ a+r) : False :=
    nonperiod ((Nat.dvd_add_iff_right (n:=r) left).mpr right)
  rw [hre] at d
  by_cases interior : i < r
  · have d0 := (inner i ii interior q bound).mp d
    have d1 := (inner i ii interior 1 (by omega)).mpr d0
    exact divide d0 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d1)
  · have eqr : i=r := by omega
    have chosen : P ∣ n+(q+1)*r := by simpa [Nat.succ_mul,eqr,Nat.add_assoc] using d
    have d1 : P ∣ n+r := by
      by_cases mid : q+1 < b
      · exact (middle (q+1) (Nat.succ_pos q) mid).mp chosen
      · have eqb : q+1=b := by omega
        exact edge (eqb ▸ chosen)
    have d2 := (middle 2 (by omega) (by omega)).mpr d1
    exact divide d1 (by simpa [two_mul,Nat.add_assoc] using d2)

/-- A consecutive list of radix-b valuations cannot realize the array
forced by a b-fold period through a full chunk when b≥3. -/
theorem no_periodic_radix_array (b r n : ℕ) (hb : 3 ≤ b) (hr : 0 < r)
    (inner : ∀ i, 0 < i → i < r → ∀ q, q < b →
      padicValNat b (n+q*r+i) = padicValNat b (n+i))
    (middle : ∀ q, 0 < q → q < b → padicValNat b (n+q*r) = padicValNat b (n+r))
    (edge : padicValNat b (n+b*r) ≤ padicValNat b (n+r)) : False := by
  let e := padicValNat b r
  let P := b^(e+1)
  have b1 : b ≠ 1 := by omega
  have char (x : ℕ) (hx : 0 < x) : P ∣ x ↔ e+1 ≤ padicValNat b x :=
    Nat.pow_dvd_iff_le_padicValNat b1 hx.ne'
  apply no_ruler_array_of_three b r n P hb hr (by dsimp [P]; positivity)
  · dsimp [P]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hr ((Nat.pow_dvd_iff_le_padicValNat b1 hr.ne').mpr le_rfl))
  · rw [char _ hr]; dsimp [e]; omega
  · intro i hi hir q hq
    rw [char _ (by omega),char _ (by omega),inner i hi hir q hq]
  · intro q hq hqb
    have qr : 0 < q*r := Nat.mul_pos hq hr
    rw [char _ (by omega),char _ (by omega),middle q hq hqb]
  · have br : 0 < b*r := Nat.mul_pos (by omega) hr
    rw [char _ (by omega),char _ (by omega)]
    omega

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

/-- Encode reversed payload chunks using runs of h+1 copies of m as separators. -/
def radixMarked (m h : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | d::ds => (d ++ List.replicate (h+1) m) ++ radixMarked m h ds

private theorem marker_short (m h : ℕ) (d tail p : List ℕ) {b : ℕ} {z : List ℕ} (hb : b≠m)
    (hs : p.length < d.length+(h+1))
    (hp : p ++ b::z <+: (d++List.replicate (h+1) m)++tail) : p <+: d := by
  let W := (d++List.replicate (h+1) m)++tail
  have pp : p <+: W := (List.prefix_append ..).trans hp
  have dd : d <+: W := ⟨List.replicate (h+1) m ++ tail,by simp [W,List.append_assoc]⟩
  by_cases le : p.length ≤ d.length
  · exact List.prefix_of_prefix_length_le pp dd le
  · obtain ⟨v,hh⟩ := List.prefix_of_prefix_length_le dd pp (by omega)
    have vh : v++b::z <+: List.replicate (h+1) m ++ tail := clear_marker_prefix d (by
      simpa [←hh,List.append_assoc] using hp)
    have vp : v++[b] <+: List.replicate (h+1) m ++ tail :=
      (show v++[b] <+: v++b::z from ⟨z,by simp⟩).trans vh
    have lens := congrArg List.length hh
    simp at lens
    have incl := List.prefix_of_prefix_length_le vp (List.prefix_append ..)
      (by simp; omega : (v++[b]).length ≤ (List.replicate (h+1) m).length)
    have mb : b ∈ List.replicate (h+1) m := incl.subset (by simp)
    exact (hb (List.eq_of_mem_replicate mb)).elim

private theorem read_radix_word (m h : ℕ) (ds : List (List ℕ)) (clean : ∀ d ∈ ds, m ∉ d)
    (p : List ℕ) (b : ℕ) (z : List ℕ) (hb : b ≠ m) (pre : p ++ b::z <+: radixMarked m h ds) :
    ∃ as bs u, ds = as ++ bs ∧ p = radixMarked m h as ++ u ∧ m ∉ u ∧
      u ++ b::z <+: radixMarked m h bs := by
  induction ds generalizing p with
  | nil => obtain ⟨w,hw⟩ := pre; simp [radixMarked,List.append_assoc] at hw
  | cons d ds ih =>
    let c := d ++ List.replicate (h+1) m
    change p ++ b::z <+: c ++ radixMarked m h ds at pre
    have hp : p <+: c ++ radixMarked m h ds := (List.prefix_append ..).trans pre
    have hc : c <+: c ++ radixMarked m h ds := List.prefix_append ..
    by_cases hcp : c.length ≤ p.length
    · obtain ⟨v,hv⟩ := List.prefix_of_prefix_length_le hc hp hcp
      have hrest : v ++ b::z <+: radixMarked m h ds := clear_marker_prefix c (by
        simpa [← hv,List.append_assoc] using pre)
      obtain ⟨as,bs,u,hab,he,hu,hh⟩ := ih (by aesop) v hrest
      exact ⟨d::as,bs,u,by simp [hab],by simp [radixMarked,c,List.append_assoc,←hv,he],hu,hh⟩
    · have pd := marker_short m h d (radixMarked m h ds) p hb (by simpa [c] using hcp) pre
      exact ⟨[],d::ds,p,rfl,rfl,fun bad => clean d (by simp) (pd.subset bad),pre⟩

private theorem radix_head (m h : ℕ) {d e u v : List ℕ} (hd : m ∉ d) (he : m ∉ e)
    (pre : (d ++ List.replicate (h+1) m) ++ u <+: (e ++ List.replicate (h+1) m) ++ v) :
    d=e ∧ u <+: v := by
  obtain ⟨z,hz⟩ := pre
  have first := congrArg (List.takeWhile (· != m)) hz
  have eq : d=e := by
    simpa only [List.replicate_succ,List.append_assoc,List.cons_append,
      take_delimited _ _ _ hd,take_delimited _ _ _ he] using first
  subst e
  exact ⟨rfl,⟨z,List.append_cancel_left (as:=d++List.replicate (h+1) m) (by
    simpa only [List.append_assoc] using hz)⟩⟩

private theorem radix_read_whole (m h : ℕ) (as bs : List (List ℕ)) (u : List ℕ)
    (ha : ∀ d ∈ as, m ∉ d) (hb : ∀ d ∈ bs, m ∉ d)
    (pre : radixMarked m h as ++ u <+: radixMarked m h bs) :
    ∃ t, bs = as++t ∧ u <+: radixMarked m h t := by
  induction as generalizing bs with
  | nil => exact ⟨bs,rfl,by simpa [radixMarked] using pre⟩
  | cons a as ih =>
    cases bs with
    | nil => obtain ⟨w,hw⟩ := pre; simp [radixMarked,List.append_assoc] at hw
    | cons b bs =>
      obtain ⟨rfl,rest⟩ := radix_head m h (ha a (by simp)) (hb b (by simp)) (by
        simpa [radixMarked,List.append_assoc] using pre)
      obtain ⟨z,hz,hu⟩ := ih bs (by aesop) (by aesop) rest
      exact ⟨z,by simp [hz],hu⟩

private def repeatChunks (row : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => []
  | n+1 => row ++ repeatChunks row n

/-- Parse all junction chunks of a repeated word after its first occurrence. -/
private theorem radix_rows (m h : ℕ) (d z : List ℕ) (mid : List (List ℕ)) (k : ℕ)
    (hd : m ∉ d) (hz : m ∉ z) (hm : ∀ e ∈ mid, m ∉ e)
    (ds : List (List ℕ)) (hc : ∀ e ∈ ds, m ∉ e)
    (p : z++wordCopies (radixMarked m h (d::mid) ++ z) k <+: radixMarked m h ds) :
    ∃ rest, ds = repeatChunks ((z++d)::mid) k ++ rest ∧ z <+: radixMarked m h rest := by
  induction k generalizing ds with
  | zero => exact ⟨ds,rfl,by simpa [wordCopies] using p⟩
  | succ k ih =>
    have pass : radixMarked m h ((z++d)::mid) ++
        (z++wordCopies (radixMarked m h (d::mid)++z) k) <+: radixMarked m h ds := by
      simpa [radixMarked,wordCopies,List.append_assoc] using p
    obtain ⟨tail,ht,more⟩ := radix_read_whole m h _ ds _ (by simpa [hz,hd] using hm) hc pass
    obtain ⟨rest,hr,fin⟩ := ih tail (by aesop) more
    exact ⟨rest,by simp [repeatChunks,ht,hr,List.append_assoc],fin⟩

/-- A power reaching across a delimiter identifies all interior payloads and
the exact common form of its middle junctions. -/
theorem radix_marker_alignment (m h k : ℕ) (d y : List ℕ) (ds : List (List ℕ))
    (clean : ∀ e ∈ d::ds, m ∉ e) (hd : d ≠ []) (hy : m ∈ y)
    (p : wordCopies y (k+2) <+: radixMarked m h (d::ds)) :
    ∃ middle z rest, ds = middle ++ repeatChunks ((z++d)::middle) (k+1) ++ rest ∧
      y = radixMarked m h (d::middle) ++ z ∧ m ∉ z ∧ z <+: radixMarked m h rest := by
  obtain ⟨b,v,he⟩ := List.exists_cons_of_ne_nil (show y≠[] by intro emp; simp [emp] at hy)
  obtain ⟨c,t,hhead⟩ := List.exists_cons_of_ne_nil hd
  have two : y++y <+: radixMarked m h (d::ds) :=
    (show y++y <+: wordCopies y (k+2) from
      ⟨wordCopies y k,by simp [wordCopies,List.append_assoc]⟩).trans p
  have bn : b ≠ m := by
    have eq := (List.cons_prefix_cons.mp (by simpa only [he,hhead,radixMarked,List.cons_append] using two)).1
    have nf := clean d (by simp)
    aesop
  have rd : y++b::v <+: radixMarked m h (d::ds) := by simpa only [←he] using two
  obtain ⟨as,bs,z,decomp,split,hz,more⟩ := read_radix_word m h _ clean y b v bn rd
  cases as with
  | nil => simp [radixMarked] at split; exact (hz (split ▸ hy)).elim
  | cons a mid =>
    obtain ⟨rfl,dt⟩ := List.cons.inj decomp
    have jam : z++wordCopies (radixMarked m h (d::mid) ++ z) (k+1) <+: radixMarked m h bs := by
      have cut := p
      rw [show wordCopies y (k+2)=y++wordCopies y (k+1) from rfl,split] at cut
      rw [decomp] at cut
      have add (u v : List (List ℕ)) : radixMarked m h (u++v) = radixMarked m h u ++ radixMarked m h v := by
        induction u with | nil => simp [radixMarked] | cons a u ih => simp [radixMarked,ih,List.append_assoc]
      rw [add] at cut
      exact clear_marker_prefix _ (by simpa only [List.append_assoc] using cut)
    obtain ⟨rest,hr,fin⟩ := radix_rows m h d z mid _ (clean d (by simp)) hz (by aesop) bs (by aesop) jam
    exact ⟨mid,z,rest,by simp [dt,hr,List.append_assoc],split,hz,fin⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private def radixBack (b : ℕ) (F : ℕ → List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | k+1 => (F (padicValNat b (k+1))).reverse :: radixBack b F k

private theorem radix_back_length (b : ℕ) (F : ℕ → List ℕ) (k : ℕ) : (radixBack b F k).length = k := by
  induction k <;> simp_all [radixBack]

private theorem radix_back_read (b : ℕ) (F : ℕ → List ℕ) {k i : ℕ} (hi : i < k) :
    (radixBack b F k)[i]? = some (F (padicValNat b (k-i))).reverse := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [radixBack]
    | succ i => simpa [radixBack] using ih (i:=i) (by omega)

private theorem radix_back_clean (m b : ℕ) (F : ℕ → List ℕ) (free : ∀ e, m ∉ F e) (k : ℕ) :
    ∀ d ∈ radixBack b F k, m ∉ d := by
  induction k with
  | zero => simp [radixBack]
  | succ k ih => simpa [radixBack,free] using ih

private theorem repeat_length (R : List (List ℕ)) (u : ℕ) :
    (repeatChunks R u).length = u*R.length := by
  induction u with
  | zero => simp [repeatChunks]
  | succ u ih => simp [repeatChunks,ih,Nat.succ_mul,Nat.add_comm]

private theorem row_element (R rest : List (List ℕ)) (t q i : ℕ) (hq : q<t) (hi : i<R.length) :
    (repeatChunks R t ++ rest)[q*R.length+i]? = R[i]? := by
  induction t generalizing q with
  | zero => omega
  | succ t ih =>
    cases q with
    | zero => simp [repeatChunks,List.append_assoc,List.getElem?_append,hi]
    | succ q =>
      have l : ¬ (q+1)*R.length+i < R.length := by rw [Nat.succ_mul]; omega
      have e : (q+1)*R.length+i-R.length=q*R.length+i := by rw [Nat.succ_mul]; omega
      simpa only [repeatChunks,List.append_assoc,List.getElem?_append,if_neg l,e] using ih q (by omega)

private theorem mixed_element (a d : List ℕ) (mid rest : List (List ℕ)) (b r q i : ℕ)
    (rdef : r=mid.length+1) (hq : q<b) (hi : i<r) :
    (((a::mid) ++ repeatChunks (d::mid) (b-1)) ++ rest)[q*r+i]? =
      ((if q=0 then a else d)::mid)[i]? := by
  have sz : (a::mid).length = r := by simp [rdef]
  rw [List.append_assoc, List.getElem?_append]
  cases q with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,sz,if_pos hi,if_true]
  | succ q =>
    have notlt : ¬(q+1)*r+i < r := by rw [Nat.succ_mul]; omega
    have e : (q+1)*r+i-r=q*r+i := by rw [Nat.succ_mul]; omega
    simp only [sz,if_neg notlt,e,Nat.succ_ne_zero,if_false]
    have em := row_element (d::mid) rest (b-1) q i (by omega) (by simpa [rdef] using hi)
    simpa only [List.length_cons,← rdef] using em

private theorem reverse_offset (b n r q i : ℕ) (F : ℕ → List ℕ) (hq : q<b)
    (hi : 0 < i) (hir : i ≤ r) :
    (radixBack b F (n+b*r))[(b-1-q)*r+(r-i)]? = some (F (padicValNat b (n+q*r+i))).reverse := by
  obtain ⟨v,hb⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ b by omega)
  have mult : b*r = q*r+r+v*r := by rw [hb]; ring
  have dif : b-1-q=v := by omega
  rw [dif,radix_back_read b F (by omega), show n+b*r-(v*r+(r-i))=n+q*r+i by omega]

private theorem aligned_radix_contradiction (b k : ℕ) (F : ℕ → List ℕ) (hb : 3 ≤ b)
    (strict : StrictMono (fun e => (F e).length))
    (d z : List ℕ) (mid rest : List (List ℕ))
    (he : radixBack b F k = ((d::mid) ++ repeatChunks ((z++d)::mid) (b-1)) ++ rest) :
    False := by
  let r := mid.length+1
  let n := rest.length
  have hr : 0 < r := Nat.succ_pos _
  have len := congrArg List.length he
  simp only [radix_back_length,List.length_append,List.length_cons,repeat_length] at len
  have kb : k = n+b*r := by
    have eb : b=b-1+1 := by omega
    have sum : b*r = (b-1)*r+r := by calc
      b*r = (b-1+1)*r := congrArg (·*r) eb
      _ = _ := by ring
    rw [sum]
    change k = n+((b-1)*r+r)
    change k = r+(b-1)*r+n at len
    omega
  have obtain_eq (q i : ℕ) (hq : q<b) (hi : 0 < i) (hir : i≤r) :
      some (F (padicValNat b (n+q*r+i))).reverse =
        ((if b-1-q=0 then d else z++d)::mid)[r-i]? := by
    have query := mixed_element d (z++d) mid rest b r (b-1-q) (r-i) rfl (by omega) (by omega)
    rw [←he,kb,reverse_offset b n r q i F hq hi hir] at query
    exact query
  have hinj {e f : ℕ} (eq : some (F e).reverse = some (F f).reverse) : e=f :=
    strict.injective (congrArg List.length (List.reverse_inj.mp (Option.some.inj eq)))
  apply no_periodic_radix_array b r n hb hr
  · intro i hi hir q hq
    have a := obtain_eq q i hq hi hir.le
    have bb := obtain_eq 0 i (by omega) hi hir.le
    have restore : r-i=(r-i-1)+1 := by omega
    rw [restore] at a bb
    apply hinj
    simpa only [Nat.zero_mul,Nat.add_zero] using a.trans bb.symm
  · intro q hq hqb
    obtain ⟨t,qt⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have tr : t+1<b := by omega
    have a := obtain_eq t r (by omega) hr le_rfl
    have bb := obtain_eq 0 r (by omega) hr le_rfl
    have na : ¬b-1-t=0 := by omega
    have nb : ¬b-1-0=0 := by omega
    simp only [Nat.sub_self,List.getElem?_cons_zero,if_neg na,if_neg nb,Nat.zero_mul,Nat.add_zero] at a bb
    have e := hinj (a.trans bb.symm)
    simpa [qt,Nat.succ_mul,Nat.add_assoc] using e
  · have a := obtain_eq (b-1) r (by omega) hr le_rfl
    have bb := obtain_eq 0 r (by omega) hr le_rfl
    have nb : ¬b-1-0=0 := by omega
    simp only [Nat.sub_self,List.getElem?_cons_zero,if_true,if_neg nb,Nat.zero_mul,Nat.add_zero] at a bb
    have ed : (b-1)*r+r=b*r := by
      rw [←Nat.succ_mul, show (b-1).succ=b by omega]
    have hbb := congrArg List.length (Option.some.inj bb)
    have haa := congrArg List.length (Option.some.inj a)
    simp [Nat.add_assoc,ed] at hbb haa
    by_contra! low
    have bad := strict low
    dsimp at bad
    omega

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem radix_app (m h : ℕ) (a b : List (List ℕ)) :
    radixMarked m h (a++b) = radixMarked m h a ++ radixMarked m h b := by
  induction a with
  | nil => simp [radixMarked]
  | cons d a ih => simp [radixMarked,ih,List.append_assoc]

private theorem code_rows (m h : ℕ) (A : List (List ℕ)) (k : ℕ) :
    radixMarked m h (repeatChunks A k) = wordCopies (radixMarked m h A) k := by
  induction k <;> simp_all [repeatChunks,wordCopies,radixMarked,radix_app]

private theorem rows_mem (A : List (List ℕ)) (k : ℕ) {e} (h : e ∈ repeatChunks A k) : e ∈ A := by
  induction k with
  | zero => simp [repeatChunks] at h
  | succ k ih =>
    rcases List.mem_append.mp h with hit | rest
    · exact hit
    · exact ih rest

private theorem rotate_prefix_copies (a b : List ℕ) (k : ℕ) :
    wordCopies (a++b) (k+1) = a ++ wordCopies (b++a) k ++ b := by
  induction k with
  | zero => simp [wordCopies]
  | succ k ih => simpa only [wordCopies,List.append_assoc] using congrArg ((a++b)++·) ih

private theorem radix_finish_marker (m h s : ℕ) (hs : s<h+1) (as bs : List (List ℕ)) (u : List ℕ)
    (ha : ∀ e ∈ as, m ∉ e) (hb : ∀ e ∈ bs, m ∉ e)
    (whole : u++List.replicate s m = radixMarked m h as) (up : u <+: radixMarked m h bs) :
    u++List.replicate s m <+: radixMarked m h bs := by
  by_cases sz : s=0
  · simpa [sz] using up
  rcases as.eq_nil_or_concat' with ha0 | ⟨A,a,rfl⟩
  · simp [ha0,radixMarked,sz] at whole
  let t := h+1-s
  have ht : 0<t := by dsimp [t]; omega
  have rep : List.replicate (h+1) m = List.replicate t m ++ List.replicate s m := by
    rw [←List.replicate_add,show t+s=h+1 by dsimp [t]; omega]
  have ue : u = (radixMarked m h A ++ a) ++ List.replicate t m := by
    apply List.append_cancel_right (bs:=List.replicate s m)
    simpa [radix_app,radixMarked,rep,List.append_assoc] using whole
  have pre : radixMarked m h A ++ (a++List.replicate t m) <+: radixMarked m h bs := by
    simpa [ue,List.append_assoc] using up
  obtain ⟨rest,eh,last⟩ := radix_read_whole m h _ bs _ (fun e he => ha e (List.mem_append_left _ he)) hb pre
  cases rest with
  | nil => simp [radixMarked,ht.ne'] at last
  | cons d ds =>
    obtain ⟨w,hw⟩ := last
    have first := congrArg (List.takeWhile (· != m)) hw
    have aa := ha a (by simp)
    have dd := hb d (by simp [eh])
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have eq : a=d := by
      simpa only [radixMarked,hv,List.replicate_succ,List.append_assoc,List.cons_append,
        take_delimited _ _ _ aa,take_delimited _ _ _ dd] using first
    subst d
    exact ⟨radixMarked m h ds,by
      rw [eh,radix_app,radixMarked,ue]
      rw [rep]
      simp only [List.append_assoc]⟩

/-- Rotating off an initial partial run of m's moves any prohibited repetition
to the nearest complete chunk boundary. This also works at radix two. -/
theorem radix_rotate_marker (m h s k : ℕ) (hs : 0<s) (hsb : s<h+1)
    (hk : s<k+2) (d : List ℕ) (ds : List (List ℕ)) (y : List ℕ)
    (clean : ∀ e ∈ d::ds, m ∉ e) (hd : d≠[]) (hy : y≠[])
    (p : wordCopies y (k+2) <+: List.replicate s m ++ radixMarked m h (d::ds)) :
    ∃ v : List ℕ, v≠[] ∧ wordCopies v (k+2) <+: radixMarked m h (d::ds) := by
  obtain ⟨c,tail,drep⟩ := List.exists_cons_of_ne_nil hd
  let R := List.replicate s m
  let W := radixMarked m h (d::ds)
  have neq : c≠m := by intro c0; exact clean d (by simp) (by simp [drep,c0])
  have oneMore : R++[c] <+: R++W := ⟨tail++List.replicate (h+1) m++radixMarked m h ds,by
    simp [W,drep,radixMarked,List.append_assoc]⟩
  have yp : y <+: R++W := (List.prefix_append y (wordCopies y (k+1))).trans p
  have rc : R <+: R++W := List.prefix_append ..
  have yl : s < y.length := by
    by_contra! small
    have sub := List.prefix_of_prefix_length_le yp rc (by simpa [R] using small)
    have yc : c ∉ y := fun mem => neq (List.eq_of_mem_replicate (sub.subset mem))
    have size := List.length_pos_iff.mpr hy
    have bound := Nat.le_mul_of_pos_right (k+2) size
    have pp : R++[c] <+: wordCopies y (k+2) :=
      List.prefix_of_prefix_length_le oneMore p (by simp [R,length_copies]; omega)
    exact subword_copies_free c y yc _ (pp.subset (by simp))
  obtain ⟨u0,yrep⟩ := List.prefix_of_prefix_length_le oneMore yp (by simp [R]; omega)
  let u := c::u0
  have ey : y = R++u := by simpa [u,List.append_assoc] using yrep.symm
  let V := u++R
  have post : wordCopies V (k+1) ++ u <+: W := clear_marker_prefix R (by
    simpa only [ey,rotate_prefix_copies,V,List.append_assoc] using p)
  have base : V ++ c::u0 <+: W := by
    apply List.IsPrefix.trans _ post
    cases k with
    | zero => simp [wordCopies,u]
    | succ k =>
      exact ⟨R ++ wordCopies V k ++ u,by simp [wordCopies,V,u,List.append_assoc]⟩
  obtain ⟨as,bs,z,hds,hV,hz,more⟩ := read_radix_word m h _ clean V c u0 neq base
  have z0 : z=[] := by
    rcases z.eq_nil_or_concat' with h | ⟨p0,a,ha⟩
    · exact h
    obtain ⟨s0,ss⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    have er : R = List.replicate s0 m ++ [m] := by
      simp [R,ss,List.replicate_add]
    have ends := congrArg List.getLast? hV
    have am : a=m := by simpa [ha,V,er,List.append_assoc] using ends.symm
    exact (hz (by simp [ha,am])).elim
  subst z
  have codeEq : V=radixMarked m h as := by simpa using hV
  have parsedPrefix : radixMarked m h (repeatChunks as (k+1)) ++ u <+: W := by
    simpa only [code_rows,←codeEq] using post
  have ca : ∀ e ∈ as, m∉e := by aesop
  obtain ⟨rest,parts,partialPrefix⟩ := radix_read_whole m h _ _ _ (fun e he => ca e (rows_mem _ _ he)) clean parsedPrefix
  have cr : ∀ e ∈ rest, m ∉ e := by
    intro e he
    apply clean e
    rw [parts]
    exact List.mem_append_right _ he
  have ready := radix_finish_marker m h s hsb as rest u ca cr codeEq partialPrefix
  obtain ⟨tail,last⟩ := ready
  refine ⟨V,by simp [V,u],tail,?_⟩
  change wordCopies V (k+2) ++ tail = radixMarked m h (d::ds)
  rw [parts,radix_app,code_rows,←codeEq,←last]
  calc
    wordCopies V (k+2) ++ tail = (wordCopies V (k+1) ++ V) ++ tail :=
      congrArg (·++tail) (copies_comm V (k+1)).symm
    _ = _ := by simp only [List.append_assoc, V, R]

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem binary_back (F : ℕ → List ℕ) (k : ℕ) :
    radixBack 2 F k = chunksBack F k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [radixBack,chunksBack,ih,Nat.factorization_def _ Nat.prime_two]

private theorem binary_marked (L : List (List ℕ)) : radixMarked 1 1 L = markedWord L := by
  induction L <;> simp_all [radixMarked,markedWord]

private theorem radix_complete_weak (m k : ℕ) (hm : 0 < m) (F : ℕ → List ℕ)
    (strict : StrictMono (fun e => (F e).length)) (nonempty : ∀ e, F e ≠ [])
    (free : ∀ e, m ∉ F e) (weak : ∀ e, curlingNumberRev (F e).reverse ≤ m) :
    curlingNumberRev (radixMarked m m (radixBack (m+1) F k)) ≤ m := by
  by_contra! big
  obtain ⟨y,hy,p⟩ := (le_curlingNumberRev_iff _ (show 0 < m+1 by omega)).mp big
  by_cases binary : m = 1
  · subst m
    rw [binary_back,binary_marked] at p
    have forbidden (e : ℕ) (v : List ℕ) (hv : v ≠ []) : ¬ v++v <+: (F e).reverse := by
      intro q
      have too := (le_curlingNumberRev_iff _ (by decide : 0<2)).mpr
        ⟨v,hv,by simpa [wordCopies] using q⟩
      exact (by have := weak e; omega)
    exact no_square_at_completed_chunk F strict nonempty free forbidden k y hy (by simpa [wordCopies] using p)
  cases k with
  | zero => simpa [radixBack,radixMarked,curlingNumberRev] using big
  | succ k =>
    let d := (F (padicValNat (m+1) (k+1))).reverse
    let ds := radixBack (m+1) F k
    have clean : ∀ e ∈ d::ds, m ∉ e := radix_back_clean m (m+1) F free (k+1)
    have hd : d ≠ [] := by simp [d,nonempty]
    change wordCopies y (m+1) <+: radixMarked m m (d::ds) at p
    by_cases hit : m ∈ y
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m+1 by omega)
      have eq : m+1 = j+2 := by omega
      obtain ⟨mid,z,rest,join,_,_,_⟩ := radix_marker_alignment m m j d y ds clean hd hit (by rw [←eq]; exact p)
      apply aligned_radix_contradiction (m+1) (k+1) F (by omega) strict d z mid rest
      have count : (m+1)-1=j+1 := by omega
      change d::ds = _
      rw [count,join]
      simp only [List.cons_append]
    · have dpre : d <+: radixMarked m m (d::ds) :=
        ⟨List.replicate (m+1) m ++ radixMarked m m ds, by simp only [radixMarked,List.append_assoc]⟩
      have hfree := subword_copies_free m y hit (m+1)
      have bound : wordCopies y (m+1) <+: d := by
        by_contra! bad
        have lt : d.length < (wordCopies y (m+1)).length := by
          by_contra! le
          exact bad (List.prefix_of_prefix_length_le p dpre le)
        have marker : d ++ [m] <+: radixMarked m m (d::ds) := by
          refine ⟨List.replicate m m ++ radixMarked m m ds,?_⟩
          simp [radixMarked,List.replicate_succ,List.append_assoc]
        exact hfree ((List.prefix_of_prefix_length_le marker p (by simp; omega)).subset (by simp))
      have too := (le_curlingNumberRev_iff _ (show 0 < m+1 by omega)).mpr ⟨y,hy,bound⟩
      have ceiling := weak (padicValNat (m+1) (k+1))
      change m+1 ≤ curlingNumberRev d at too
      change curlingNumberRev d ≤ m at ceiling
      omega

/-- A prefix ending anywhere in the next marker run still has small curl. -/
theorem radix_weak_markers (m k s : ℕ) (hm : 0 < m) (hs : s < m+1) (F : ℕ → List ℕ)
    (strict : StrictMono (fun e => (F e).length)) (nonempty : ∀ e, F e ≠ [])
    (free : ∀ e, m ∉ F e) (weak : ∀ e, curlingNumberRev (F e).reverse ≤ m) :
    curlingNumberRev (List.replicate s m ++ radixMarked m m (radixBack (m+1) F k)) ≤ m := by
  by_cases sz : s=0
  · simpa [sz] using radix_complete_weak m k hm F strict nonempty free weak
  by_contra! big
  obtain ⟨y,hy,p⟩ := (le_curlingNumberRev_iff _ (show 0 < m+1 by omega)).mp big
  cases k with
  | zero =>
    have len := p.length_le
    simp [radixBack,radixMarked,length_copies] at len
    have atLeast := Nat.le_mul_of_pos_right (m+1) (List.length_pos_iff.mpr hy)
    omega
  | succ k =>
    let d := (F (padicValNat (m+1) (k+1))).reverse
    let ds := radixBack (m+1) F k
    have clean : ∀ e ∈ d::ds, m ∉ e := radix_back_clean m (m+1) F free (k+1)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m+1 by omega)
    have eq : m+1 = j+2 := by omega
    obtain ⟨v,hv,hp⟩ := radix_rotate_marker m m s j (by omega) hs (by omega) d ds y clean
      (by simp [d,nonempty]) hy (by rw [←eq]; exact p)
    have too : m+1 ≤ curlingNumberRev (radixMarked m m (d::ds)) :=
      (le_curlingNumberRev_iff _ (show 0 < m+1 by omega)).mpr ⟨v,hv,by simpa only [←eq] using hp⟩
    have stop := radix_complete_weak m (k+1) hm F strict nonempty free weak
    change curlingNumberRev (radixMarked m m (d::ds)) ≤ m at stop
    omega

private def completeFinitePayloads (m J : ℕ) (F : ℕ → List ℕ) (e : ℕ) : List ℕ :=
  if e ≤ J then F e else List.replicate ((F J).length+e) (m+1) ++ [m+2]

/-- At every marker only the finitely many levels that have occurred matter. -/
theorem finite_radix_weak_markers (m k s J : ℕ) (hm : 0 < m) (hs : s < m+1)
    (hk : k < (m+1)^(J+1)) (F : ℕ → List ℕ)
    (growth : ∀ e < J, (F e).length < (F (e+1)).length)
    (nonempty : ∀ e ≤ J, F e ≠ []) (free : ∀ e ≤ J, m ∉ F e)
    (weak : ∀ e ≤ J, curlingNumberRev (F e).reverse ≤ m) :
    curlingNumberRev (List.replicate s m ++ radixMarked m m (radixBack (m+1) F k)) ≤ m := by
  let E := completeFinitePayloads m J F
  have strict : StrictMono (fun e => (E e).length) := by
    apply strictMono_nat_of_lt_succ
    intro e
    by_cases small : e < J
    · simpa [E,completeFinitePayloads,small.le,show e+1 ≤ J by omega] using growth e small
    · by_cases eq : e=J
      · subst e; simp [E,completeFinitePayloads]
      · simp [E,completeFinitePayloads,show ¬e ≤ J by omega,show ¬e+1 ≤ J by omega]
  have pos (e : ℕ) : E e ≠ [] := by
    by_cases h : e ≤ J <;> simp [E,completeFinitePayloads,h,nonempty]
  have clean (e : ℕ) : m ∉ E e := by
    by_cases h : e ≤ J <;> simp [E,completeFinitePayloads,h,free] <;> omega
  have small (e : ℕ) : curlingNumberRev (E e).reverse ≤ m := by
    by_cases h : e ≤ J
    · simpa [E,completeFinitePayloads,h] using weak e h
    · rw [show (E e).reverse = (m+2)::(List.replicate ((F J).length+e) (m+1)).reverse by
          simp [E,completeFinitePayloads,h]]
      by_contra! big
      obtain ⟨y,hy,p⟩ := (le_curlingNumberRev_iff _ (show 0 < m+1 by omega)).mp big
      obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil hy
      have twice : (x::xs)++(x::xs) <+: wordCopies (x::xs) (m+1) := by
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m+1 by omega)
        rw [show m+1 = d+2 by omega]
        exact ⟨wordCopies (x::xs) d,by simp [wordCopies,List.append_assoc]⟩
      have pref := twice.trans p
      obtain ⟨rfl,rest⟩ := List.cons_prefix_cons.mp (by simpa only [List.cons_append] using pref)
      have repeatHead : m+2 ∈ (List.replicate ((F J).length+e) (m+1)).reverse :=
        rest.subset (by simp)
      simp at repeatHead
  have same (i : ℕ) (hi : i ≤ k) : radixBack (m+1) E i = radixBack (m+1) F i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have byVal : padicValNat (m+1) (i+1) ≤ J := by
        by_contra! large
        change J < padicValNat (m+1) i.succ at large
        have divides : (m+1)^(J+1) ∣ i+1 :=
          (Nat.pow_dvd_iff_le_padicValNat (by omega : m+1 ≠ 1) (Nat.succ_ne_zero i)).mpr (by omega)
        have lower := Nat.le_of_dvd (Nat.succ_pos i) divides
        omega
      simp only [radixBack, E, completeFinitePayloads,if_pos byVal]
      rw [ih (by omega)]
  rw [←same k le_rfl]
  exact radix_weak_markers m k s hm hs E strict pos clean small

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private def radixFront (m : ℕ) (F : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => radixFront m F k ++
      (List.replicate (m+1) m ++ F (padicValNat (m+1) (k+1)))

private theorem front_reverse (m k : ℕ) (F : ℕ → List ℕ) :
    (radixFront m F k).reverse = radixMarked m m (radixBack (m+1) F k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [radixFront,radixMarked,radixBack,List.reverse_append,ih]

private theorem prefix_replicate_length (m b : ℕ) (v : List ℕ)
    (h : v <+: List.replicate b m) : v = List.replicate v.length m := by
  have len := h.length_le
  obtain ⟨suffix,hs⟩ := h
  have p := congrArg (List.take v.length) hs
  simpa [List.take_replicate, min_eq_left (show v.length ≤ b by simpa using len)] using p

private theorem floor_in_chunk (m b : ℕ) (P v : List ℕ) (free : m ∉ P)
    (h : v ++ [m] <+: List.replicate b m ++ P) :
    ∃ s < b, v = List.replicate s m := by
  let R := List.replicate b m
  have rp : R <+: R ++ P := List.prefix_append ..
  have small : (v++[m]).length ≤ b := by
    by_contra! big
    have vp : v <+: R ++ P := (List.prefix_append ..).trans h
    obtain ⟨w,hw⟩ := List.prefix_of_prefix_length_le rp vp (by simp [R]; simp at big; omega)
    rw [←hw,List.append_assoc] at h
    exact free ((clear_marker_prefix R h).subset (by simp))
  have p := List.prefix_of_prefix_length_le h rp (by simpa [R] using small)
  have vs := (List.prefix_append v [m]).trans p
  exact ⟨v.length,by simpa using small,prefix_replicate_length m b v vs⟩

private theorem radix_cut_before_floor (m k : ℕ) (F : ℕ → List ℕ) (free : ∀ e, m ∉ F e)
    (v : List ℕ) (pre : v ++ [m] <+: radixFront m F k) :
    ∃ i < k, ∃ s < m+1, v = radixFront m F i ++ List.replicate s m := by
  induction k with
  | zero => simp [radixFront] at pre
  | succ k ih =>
    let C := radixFront m F k
    let tail := List.replicate (m+1) m ++ F (padicValNat (m+1) (k+1))
    have c := List.prefix_append C tail
    change v ++ [m] <+: C ++ tail at pre
    by_cases small : (v ++ [m]).length ≤ C.length
    · obtain ⟨i,hi,s,hs,w⟩ := ih (List.prefix_of_prefix_length_le pre c small)
      exact ⟨i,by omega,s,hs,w⟩
    · have vp := (List.prefix_append v [m]).trans pre
      obtain ⟨z,hz⟩ := List.prefix_of_prefix_length_le c vp (by simp at small; omega)
      have tz : z++[m] <+: tail := clear_marker_prefix C (by
        rw [←hz] at pre
        simpa [List.append_assoc] using pre)
      obtain ⟨s,hs,r⟩ := floor_in_chunk m (m+1) _ z (free _) tz
      exact ⟨k,by omega,s,hs,by rw [←r]; exact hz.symm⟩

/-- Weak finite payloads suffice for every cut of a finite radix word
immediately before a floor symbol. -/
theorem finite_radix_before_floor (m k J : ℕ) (hm : 0 < m)
    (hk : k ≤ (m+1)^(J+1)) (F : ℕ → List ℕ)
    (growth : ∀ e < J, (F e).length < (F (e+1)).length)
    (nonempty : ∀ e ≤ J, F e ≠ []) (free : ∀ e, m ∉ F e)
    (weak : ∀ e ≤ J, curlingNumberRev (F e).reverse ≤ m) :
    ∀ v, v ++ [m] <+: radixFront m F k → curlingNumberRev v.reverse ≤ m := by
  intro v pre
  obtain ⟨i,hi,s,hs,eq⟩ := radix_cut_before_floor m k F free v pre
  rw [eq,List.reverse_append,List.reverse_replicate,front_reverse]
  exact finite_radix_weak_markers m i s J hm hs (hi.trans_le hk) F growth nonempty
    (fun e _ => free e) weak

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem radix_val_add (b J i r : ℕ) (hb : 1 < b) (hi : 0 < i)
    (bound : i < b^J) :
    padicValNat b (r*b^J+i) = padicValNat b i := by
  let e := padicValNat b i
  have hpos : 0 < r*b^J+i := by omega
  have characterize (d n : ℕ) (hn : 0 < n) :
      b^d ∣ n ↔ d ≤ padicValNat b n :=
    Nat.pow_dvd_iff_le_padicValNat (by omega : b ≠ 1) hn.ne'
  have smaller : e < J := by
    by_contra! h
    have := Nat.le_of_dvd hi ((characterize J i hi).mpr h)
    omega
  have shift (d : ℕ) (hd : d ≤ J) : b^d ∣ r*b^J+i ↔ b^d ∣ i := by
    have div : b^d ∣ r*b^J := dvd_mul_of_dvd_right (pow_dvd_pow b hd) r
    exact (Nat.dvd_add_iff_right div).symm
  have lo : e ≤ padicValNat b (r*b^J+i) :=
    (characterize e _ hpos).mp ((shift e smaller.le).mpr ((characterize e i hi).mpr le_rfl))
  have no : ¬ e+1 ≤ padicValNat b (r*b^J+i) := by
    intro up
    have hd := (shift (e+1) smaller).mp ((characterize (e+1) _ hpos).mpr up)
    have := (characterize (e+1) i hi).mp hd
    change e+1 ≤ e at this
    omega
  omega

private theorem radix_val_at_period (b J r : ℕ) (hb : 1 < b) (hr : 0 < r) (rb : r < b) :
    padicValNat b (r*b^J) = J := by
  have pb : 0 < b^J := by positivity
  have pos := Nat.mul_pos hr pb
  have char (d : ℕ) : b^d ∣ r*b^J ↔ d ≤ padicValNat b (r*b^J) :=
    Nat.pow_dvd_iff_le_padicValNat (by omega : b ≠ 1) pos.ne'
  have lower := (char J).mp (dvd_mul_left _ _)
  have no : ¬ J+1 ≤ padicValNat b (r*b^J) := by
    intro up
    have h := (char (J+1)).mpr up
    rw [pow_succ',Nat.mul_comm b, Nat.mul_comm r] at h
    obtain ⟨a,ha⟩ := h
    have eq : r = b*a := Nat.eq_of_mul_eq_mul_left pb (by simpa [Nat.mul_assoc] using ha)
    have := Nat.le_of_dvd hr (show b ∣ r from ⟨a,eq⟩)
    omega
  omega

private theorem radix_val_power (b J : ℕ) (hb : 1 < b) : padicValNat b (b^J) = J := by
  simpa using radix_val_at_period b J 1 hb (by decide) hb

private theorem radix_val_clamped_row (b J r i : ℕ) (hb : 1 < b) (rb : r < b)
    (hi : 0 < i) (hP : i ≤ b^J) :
    min (padicValNat b (r*b^J+i)) J = min (padicValNat b i) J := by
  rcases Nat.lt_or_eq_of_le hP with small | eq
  · rw [radix_val_add b J i r hb hi small]
  subst i
  rw [radix_val_power b J hb,min_self,←Nat.succ_mul]
  have pos : 0 < (r+1)*b^J := Nat.mul_pos (Nat.succ_pos _) (by positivity)
  have lower := (Nat.pow_dvd_iff_le_padicValNat (by omega : b ≠ 1) pos.ne').mp
    (dvd_mul_left (b^J) (r+1))
  exact min_eq_right lower

private def ceilingPayload (J : ℕ) (F : ℕ → List ℕ) (e : ℕ) : List ℕ := F (min e J)

private theorem front_completed_copies (m J r : ℕ) (hm : 0 < m) (hr : r ≤ m+1) (F : ℕ → List ℕ) :
    radixFront m (ceilingPayload J F) (r*(m+1)^J) =
      wordCopies (radixFront m (ceilingPayload J F) ((m+1)^J)) r := by
  let b := m+1
  let P := b^J
  let E := ceilingPayload J F
  have shift (q i : ℕ) (hq : q < b) (hi : i ≤ P) :
      radixFront m E (q*P+i) = radixFront m E (q*P) ++ radixFront m E i := by
    induction i with
    | zero => simp [radixFront]
    | succ i ih =>
      rw [←Nat.add_assoc]
      conv_lhs => rw [radixFront]
      conv_rhs => rw [radixFront]
      rw [ih (by omega)]
      have val := radix_val_clamped_row b J q (i+1) (by dsimp [b]; omega) hq (by omega) hi
      have ep : E (padicValNat b (q*P+i+1)) = E (padicValNat b (i+1)) := by
        dsimp [E,ceilingPayload]
        rw [Nat.add_assoc,val]
      change _ ++ (List.replicate b m ++ E (padicValNat b (q*P+i+1))) =
        _ ++ (_ ++ (List.replicate b m ++ E (padicValNat b (i+1))))
      rw [ep,List.append_assoc]
  change radixFront m E (r*P) = wordCopies (radixFront m E P) r
  induction r with
  | zero => simp [wordCopies,radixFront]
  | succ r ih =>
    rw [Nat.succ_mul,shift r P (by omega) le_rfl,ih (by omega)]
    exact copies_comm _ _

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem radix_val_lt_of_lt_pow (b J i : ℕ) (hb : 1 < b) (hi : 0 < i)
    (bound : i < b^J) : padicValNat b i < J := by
  by_contra! h
  have div : b^J ∣ i := (Nat.pow_dvd_iff_le_padicValNat (by omega : b ≠ 1) hi.ne').mpr h
  exact (not_le_of_gt bound) (Nat.le_of_dvd hi div)

private theorem front_same_before_power (m J k : ℕ) (hm : 0 < m) (hk : k < (m+1)^J)
    (F G : ℕ → List ℕ) (eq : ∀ e < J, F e = G e) :
    radixFront m F k = radixFront m G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have val := radix_val_lt_of_lt_pow (m+1) J (k+1) (by omega) (by omega) hk
    simp only [radixFront,ih (by omega),eq _ val]

private theorem front_append_payload (m J : ℕ) (hm : 0 < m) (F G : ℕ → List ℕ) (z : List ℕ)
    (agree : ∀ e < J, F e = G e) (top : G J = F J ++ z) :
    radixFront m G ((m+1)^J) = radixFront m F ((m+1)^J) ++ z := by
  have positive : 0 < (m+1)^J := by positivity
  obtain ⟨k,eqk⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  change (m+1)^J = k+1 at eqk
  have val : padicValNat (m+1) (k+1) = J := by
    rw [←eqk]
    exact radix_val_power (m+1) J (by omega)
  have past := front_same_before_power m J k hm (by rw [eqk]; omega) F G agree
  rw [eqk,radixFront,radixFront,val,←past,top]
  simp only [List.append_assoc]

private theorem front_le_ceiling (m J k : ℕ) (hm : 0 < m) (hk : k ≤ (m+1)^J)
    (F : ℕ → List ℕ) : radixFront m (ceilingPayload J F) k = radixFront m F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have val : padicValNat (m+1) (k+1) ≤ J := by
      rcases Nat.lt_or_eq_of_le hk with h | h
      · exact (radix_val_lt_of_lt_pow (m+1) J (k+1) (by omega) (by omega) h).le
      · rw [h,radix_val_power (m+1) J (by omega)]
    simp only [radixFront,ih (by omega),ceilingPayload,min_eq_left val]

/-- At the next promotion, repeating a full block creates all radix rows.
Only the final payload is extended by the new upper-order symbol. -/
theorem front_promote_payload (m J : ℕ) (hm : 0 < m) (F G : ℕ → List ℕ) (x : ℕ)
    (agree : ∀ e ≤ J, F e = G e) (next : G (J+1) = F J ++ [x]) :
    radixFront m G ((m+1)^(J+1)) =
      wordCopies (radixFront m F ((m+1)^J)) (m+1) ++ [x] := by
  have step := front_append_payload m (J+1) hm (ceilingPayload J F) G [x]
    (by intro e h; simp [ceilingPayload, min_eq_left (show e ≤ J by omega),agree,show e ≤ J by omega])
    (by simpa [ceilingPayload,show min (J+1) J=J by omega] using next)
  rw [step, pow_succ',front_completed_copies m J (m+1) hm le_rfl,front_le_ceiling m J ((m+1)^J) hm le_rfl]

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

def orderWord (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    let w := orderWord m n
    w ++ [max m (curlingNumberRev w.reverse)]

theorem order_one_eq (n : ℕ) : orderWord 1 n = gijswijtPrefix n := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [orderWord, ih, word_next]
      have ne : gijswijtPrefix (n+1) ≠ [] := by
        intro h; have hl := raw_size (n+1); simp [h] at hl
      rw [max_eq_right (curl_ge_one ne)]

/-- Finite stage of the inverse promotion construction (van de Bult et al.,
equation 24). It is defined even if there is a final infinite glue. -/
def expanded (m : ℕ) : ℕ → List ℕ
  | 0 => [m]
  | n+1 =>
    let c := curlingNumberRev (orderWord (m+1) n).reverse
    let d := expanded m n
    (if c < m+1 then wordCopies d (m+1) else d) ++ [max (m+1) c]

theorem promoted_embeds (m n : ℕ) : List.Sublist (orderWord (m+1) n) (expanded m n) := by
  induction n with
  | zero => simp [orderWord]
  | succ n ih =>
    simp only [orderWord, expanded]
    apply List.Sublist.append_right
    split
    · exact ih.trans (List.prefix_append _ _).sublist
    · exact ih

/-- The finiteness inference in Corollaries 3.3–3.4: inverse promotion only
needs to realize each finite stage as a raw prefix, without any prior
termination theorem for the individual glues. -/
theorem returns_of_promotion_prefixes
    (realize : ∀ m n, 0 < m → ∃ k, expanded m n <+: orderWord m k) : ReturnsToOne := by
  have inherit (m n : ℕ) (hm : 0 < m) : ∃ k, List.Sublist (orderWord (m+1) n) (orderWord m k) := by
    obtain ⟨k,h⟩ := realize m n hm
    exact ⟨k,(promoted_embeds m n).trans h.sublist⟩
  have cofinal (m : ℕ) : ∀ n, ∃ k, List.Sublist (orderWord (m+1) n) (orderWord 1 k) := by
    induction m with
    | zero => intro n; exact ⟨n,List.Sublist.refl _⟩
    | succ m ih =>
      intro n
      obtain ⟨k,h⟩ := inherit (m+1) n (by omega)
      obtain ⟨l,j⟩ := ih k
      exact ⟨l,h.trans j⟩
  apply returns_of_infinite_alphabet
  intro w
  obtain ⟨x,hx⟩ := (insert (0 : ℕ) w.toFinset).exists_notMem
  have nz : x ≠ 0 := by intro h; simp [h] at hx
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
  obtain ⟨k,h⟩ := cofinal m 1
  refine ⟨k,m+1,?_,by simpa using hx⟩
  rw [← order_one_eq]
  apply h.subset
  simp [orderWord,curlingNumberRev]

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

def upperCurl (i : ℕ) := curlingNumberRev (orderWord 2 i).reverse
private def upperDigit (i : ℕ) := max 2 (upperCurl i)

private theorem promoted_returns
    (realize : ∀ m n, 0 < m → ∃ k, expanded m n <+: orderWord m k) :
    ∀ b, ∃ t, upperCurl (b+t) < 2 := by
  have cofinal (m : ℕ) : ∀ n, ∃ k, List.Sublist (orderWord (m+2) n) (orderWord 2 k) := by
    induction m with
    | zero => intro n; exact ⟨n,List.Sublist.refl _⟩
    | succ m ih =>
      intro n
      obtain ⟨k,h⟩ := realize (m+2) n (by omega)
      obtain ⟨l,j⟩ := ih k
      exact ⟨l, ((promoted_embeds (m+2) n).trans h.sublist).trans j⟩
  intro b
  by_contra! no
  have closed (t : ℕ) : orderWord 2 (b+t) ⊆ orderWord 2 b := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc,orderWord]
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ih h
      · obtain rfl := List.mem_singleton.mp h
        apply ih
        by_contra hn
        have cv := curl_after_new_symbol _ _ hn
        have hnxt := no (t+1)
        rw [← Nat.add_assoc] at hnxt
        unfold upperCurl at hnxt
        rw [orderWord, cv] at hnxt
        omega
  obtain ⟨x,hx⟩ := (insert 0 (insert 1 (orderWord 2 b).toFinset)).exists_notMem
  have large : 2 ≤ x := by
    by_contra!
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> simp at hx
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le large
  have ex : x = m+2 := by omega
  obtain ⟨k,hk⟩ := cofinal m 1
  have contains : x ∈ orderWord 2 k := hk.subset (by simp [orderWord, curlingNumberRev,ex])
  have mono {i j : ℕ} (le : i ≤ j) : orderWord 2 i <+: orderWord 2 j := by
    induction j, le using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ j _ ih => exact ih.trans (List.prefix_append ..)
  have mem : x ∈ orderWord 2 b := by
    by_cases le : k ≤ b
    · exact (mono le).subset contains
    · apply closed (k-b)
      simpa [Nat.add_sub_of_le (by omega : b ≤ k)] using contains
  simp [mem] at hx

private noncomputable def upEvent (ret : ∀ b, ∃ t, upperCurl (b+t) < 2) : ℕ → ℕ
  | 0 => 1
  | j+1 => let b := upEvent ret j + 1
           b + Nat.find (ret b)

private theorem event_low (ret : ∀ b, ∃ t, upperCurl (b+t) < 2) (j : ℕ) :
    upperCurl (upEvent ret j) < 2 := by
  cases j with
  | zero => exact (by decide : upperCurl 1 < 2)
  | succ j => exact Nat.find_spec (ret _)

private def upperTail (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 => upperTail b t ++ [upperDigit (b+t)]

private theorem tail_no_one (b t : ℕ) : 1 ∉ upperTail b t := by
  induction t with
  | zero => simp [upperTail]
  | succ t ih => simp [upperTail,upperDigit,ih]; omega

private theorem expand_no_promotions (b t : ℕ) (h : ∀ i < t, 2 ≤ upperCurl (b+i)) :
    expanded 1 (b+t) = expanded 1 b ++ upperTail b t := by
  induction t with
  | zero => simp [upperTail]
  | succ t ih =>
    have hi := h t (by omega)
    rw [← Nat.add_assoc, expanded]
    change (if upperCurl (b+t) < 2 then _ else _) ++ [upperDigit (b+t)] = _
    rw [if_neg (by omega), ih (fun i hi => h i (by omega))]
    simp [upperTail,List.append_assoc]

/-- The published finite inverse-promotion theorem alone implies the exact
disproof. Richness of the upper alphabet supplies the successive finite events. -/
theorem refute_of_inverse_promotion
    (realize : ∀ m n, 0 < m → ∃ k, expanded m n <+: orderWord m k) :
    ¬ (¬ a157261.IsMultiplicative) := by
  let ret := promoted_returns realize
  let e := upEvent ret
  let S := fun j => upperDigit (e j) :: upperTail (e j + 1) (Nat.find (ret (e j+1)))
  have blocks (j : ℕ) : gluedBlock S j = expanded 1 (e j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let b := e j+1
      change (gluedBlock S j ++ gluedBlock S j) ++ S j = expanded 1 (b + Nat.find (ret b))
      have high : ∀ i < Nat.find (ret b), 2 ≤ upperCurl (b+i) := by
        intro i hi
        exact le_of_not_gt (Nat.find_min (ret b) hi)
      rw [expand_no_promotions b _ high, ih]
      have low := event_low ret j
      change upperCurl (e j) < 2 at low
      simp only [b,expanded]
      change _ = ((if upperCurl (e j) < 2 then _ else _) ++ [upperDigit (e j)]) ++ _
      simp [low,S,wordCopies,List.append_assoc]
  apply refute_of_raw_glue_blocks S (by intro i; simp [S])
  · intro i
    simp [S,tail_no_one,upperDigit]; omega
  · intro i
    obtain ⟨k,h⟩ := realize 1 (e i) (by decide)
    rw [order_one_eq] at h
    exact ⟨k,blocks i ▸ h⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem copies_snoc (B : List ℕ) (n : ℕ) :
    wordCopies B (n+1) = wordCopies B n ++ B := by
  exact (copies_comm B n).symm

private theorem order_avoids_floor (m n : ℕ) : m ∉ orderWord (m+1) n := by
  induction n with
  | zero => simp [orderWord]
  | succ n ih => simp [orderWord,ih]; omega

/-- D begins in m. Its suffix T after the last m is strictly longer than
every m-free factor preceding that last separator. -/
private structure Dominates (m : ℕ) (D T : List ℕ) : Prop where
  starts : ∃ z, D = m :: z
  free : m ∉ T
  positive : T ≠ []
  longest : ∃ q, D = q ++ m :: T ∧
    ∀ w, m ∉ w → w <:+: q → w.length < T.length

private theorem Dominates.bound {m D T} (dom : Dominates m D T) {w} (fw : m ∉ w)
    (h : w <:+: D) : w.length ≤ T.length := by
  obtain ⟨q,eq,less⟩ := dom.longest
  rw [eq] at h
  rcases infix_split fw h with a | b
  · exact (less w fw a).le
  · exact b.length_le

private theorem Dominates.copies_bound {m D T} (dom : Dominates m D T) (r : ℕ)
    {w} (fw : m ∉ w) (h : w <:+: wordCopies D r) : w.length ≤ T.length := by
  induction r with
  | zero => simpa [wordCopies] using (h.length_le.trans (show 0 ≤ T.length from Nat.zero_le _))
  | succ r ih =>
    obtain ⟨z,hz⟩ := dom.starts
    rw [copies_snoc,hz] at h
    rcases infix_split fw h with a | b
    · exact ih (hz ▸ a)
    · exact dom.bound fw (hz ▸ List.infix_cons b)

private theorem Dominates.extend {m D T} (dom : Dominates m D T) (r x : ℕ) (xne : x ≠ m) :
    Dominates m (wordCopies D (r+1) ++ [x]) (T++[x]) := by
  obtain ⟨z,hz⟩ := dom.starts
  obtain ⟨q,eq,less⟩ := dom.longest
  refine ⟨⟨z ++ wordCopies D r ++ [x], by simp [wordCopies,List.append_assoc, hz]⟩,
    by simp [dom.free,Ne.symm xne], by simp, ?_⟩
  refine ⟨wordCopies D r ++ q, ?_, ?_⟩
  · rw [copies_snoc]; simp [eq,List.append_assoc]
  · intro w fw hw
    by_cases empty : q = []
    · rw [empty,List.append_nil] at hw
      have := dom.copies_bound r fw hw
      simp; omega
    · obtain ⟨u,v,hu⟩ := List.exists_cons_of_ne_nil empty
      have mu : u = m := by
        rw [eq,hu] at hz
        exact (List.cons.inj hz).1
      subst u
      rw [hu] at hw
      rcases infix_split fw hw with a | b
      · have := dom.copies_bound r fw a
        simp; omega
      · have hwq : w <:+: q := hu ▸ List.infix_cons b
        have := less w fw hwq
        simp; omega

private theorem expanded_dom (m n : ℕ) (hm : 0 < m) :
    Dominates m (expanded m (n+1)) (orderWord (m+1) (n+1)) := by
  induction n with
  | zero =>
    change Dominates m (wordCopies [m] (m+1) ++ [m+1]) [m+1]
    refine ⟨⟨wordCopies [m] m ++ [m+1],rfl⟩,by simp,by simp,?_⟩
    refine ⟨wordCopies [m] m,by simp [copies_snoc,List.append_assoc],?_⟩
    intro w fw hw
    have only : ∀ z ∈ wordCopies [m] m, z = m := by
      intro z hz
      suffices ∀ k, z ∈ wordCopies [m] k → z = m from this _ hz
      intro k
      induction k with
      | zero => simp [wordCopies]
      | succ k ih => simp [wordCopies]; aesop
    cases w with
    | nil => simp
    | cons x xs =>
      have ox := only x (hw.subset (by simp))
      exact (fw (by simp [ox])).elim
  | succ n ih =>
    let X := orderWord (m+1) (n+1)
    let x := max (m+1) (curlingNumberRev X.reverse)
    have nx : x ≠ m := by dsimp [x]; omega
    change Dominates m ((if _ then _ else _) ++ [x]) (X ++ [x])
    split
    · exact ih.extend m x nx
    · simpa only [wordCopies,List.append_nil] using ih.extend 0 x nx

private theorem Dominates.unique {m D T} (dom : Dominates m D T) (p r)
    (h : (p++T)++r=D) : r=[] := by
  obtain ⟨q, eq, less⟩ := dom.longest
  rw [eq] at h
  rcases occurrence_split dom.free q T p r h with ⟨z,hz⟩ | ⟨u,_,hu⟩
  · have occ : T <:+: q := ⟨p,z,hz⟩
    exact (Nat.lt_irrefl _ (less _ dom.free occ)).elim
  · have len := congrArg List.length hu
    simp at len
    exact List.length_eq_zero_iff.mp (by omega)

private theorem Dominates.boundary {m D T} (dom : Dominates m D T) (k : ℕ) (p r)
    (h : (p++T)++r=wordCopies D k) : ∃ l, r=wordCopies D l := by
  induction k generalizing p r with
  | zero =>
    exact ⟨0,(List.append_eq_nil_iff.mp h).2⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := dom.starts
    have split : (p++T)++r=wordCopies D k ++ m::u := by rw [← hu,← copies_snoc,h]
    rcases occurrence_split dom.free _ _ _ _ split with ⟨v,hv⟩ | ⟨v,_,hv⟩
    · obtain ⟨l,hl⟩ := ih _ _ hv
      refine ⟨l+1,?_⟩
      have eq : r = v++D := by
        apply List.append_cancel_left (as:=p++T)
        rw [← List.append_assoc,hv,← copies_snoc,h]
      rw [eq,hl,copies_snoc]
    · have hit : ((m::v)++T)++r=D := by simpa [hu] using congrArg (List.cons m) hv
      exact ⟨0,dom.unique _ _ hit⟩

private theorem Dominates.curl_copies {m D T} (dom : Dominates m D T) (r : ℕ) :
    curlingNumberRev (wordCopies D (r+1)).reverse =
      max (r+1) (curlingNumberRev T.reverse) := by
  let C := wordCopies D (r+1)
  let k := curlingNumberRev C.reverse
  obtain ⟨q,eq,_⟩ := dom.longest
  have Bpos : D ≠ [] := by simp [eq]
  have pos : 0 < D.length := List.length_pos_iff.mpr Bpos
  have e : C = (wordCopies D r ++ q) ++ m :: T := by
    dsimp [C]; rw [copies_snoc]; simp [eq,List.append_assoc]
  have tail : T <:+ C := by
    rw [e]; exact (List.suffix_cons m T).trans (List.suffix_append ..)
  have lo := curl_suffix_mono tail
  have lr : r+1 ≤ k := (le_curl_iff_suffix C (by omega)).mpr ⟨D,Bpos,List.suffix_refl _⟩
  change k = max (r+1) (curlingNumberRev T.reverse)
  by_contra bad
  change curlingNumberRev T.reverse ≤ k at lo
  have large : max (r+1) (curlingNumberRev T.reverse) < k := by omega
  obtain ⟨y,yn,rep⟩ := (le_curl_iff_suffix C (by omega : 0 < k)).mp le_rfl
  by_cases hm : m ∈ y
  · have y2 : y++y <:+ C := (copies_two_suffix (by omega : 2 ≤ k)).trans rep
    have last : y <:+ C := (List.suffix_append y y).trans y2
    have lastT : T <:+ y := by
      rcases List.suffix_or_suffix_of_suffix tail last with h | h
      · exact h
      · exact (dom.free (h.subset hm)).elim
    obtain ⟨z,hz⟩ := lastT
    obtain ⟨p,hp⟩ := y2
    have hit : ((p++z)++T)++y = C := by simpa [List.append_assoc,hz] using hp
    obtain ⟨l,hl⟩ := dom.boundary (r+1) _ _ hit
    have lp : 0 < l := by
      by_contra! zero
      have : l = 0 := by omega
      simp [this,wordCopies] at hl
      contradiction
    have ylen : D.length ≤ y.length := by
      rw [hl,length_copies]
      simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right D.length lp
    have maxLen := rep.length_le
    change (wordCopies y k).length ≤ (wordCopies D (r+1)).length at maxLen
    rw [length_copies,length_copies] at maxLen
    have := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left k ylen).trans maxLen) pos
    omega
  · have localRep : wordCopies y k <:+ T :=
      suffix_past_delimiter m _ _ _ (subword_copies_free m y hm k) (e ▸ rep)
    have := (le_curl_iff_suffix T (by omega : 0 < k)).mpr ⟨y,yn,localRep⟩
    omega

theorem curl_expanded_power (m n r : ℕ) (hm : 0 < m) :
    curlingNumberRev (wordCopies (expanded m (n+1)) (r+1)).reverse =
      max (r+1) (curlingNumberRev (orderWord (m+1) (n+1)).reverse) :=
  (expanded_dom m n hm).curl_copies r

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem curl_expanded_all (m n r : ℕ) (hm : 0 < m) :
    curlingNumberRev (wordCopies (expanded m n) (r+1)).reverse =
      max (r+1) (curlingNumberRev (orderWord (m+1) n).reverse) := by
  cases n with
  | succ n => exact curl_expanded_power m n r hm
  | zero =>
    change curlingNumberRev (wordCopies [m] (r+1)).reverse = max (r+1) 0
    rw [max_eq_left (Nat.zero_le _)]
    have hl : r+1 ≤ curlingNumberRev (wordCopies [m] (r+1)).reverse :=
      (le_curl_iff_suffix _ (by omega)).mpr ⟨[m],by simp,List.suffix_refl _⟩
    by_contra ne
    let C := wordCopies [m] (r+1)
    let k := curlingNumberRev C.reverse
    change k ≠ r+1 at ne
    change r+1 ≤ k at hl
    have big : r+1 < k := by omega
    obtain ⟨y,hy,hs⟩ := (le_curl_iff_suffix C (by omega : 0 < k)).mp le_rfl
    have len := hs.length_le
    change (wordCopies y k).length ≤ (wordCopies [m] (r+1)).length at len
    simp only [length_copies, List.length_singleton, Nat.mul_one] at len
    have := Nat.le_mul_of_pos_right k (List.length_pos_iff.mpr hy)
    omega

private theorem order_size (m n : ℕ) : (orderWord m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orderWord,ih]

private theorem prefix_next_order (m : ℕ) {v : List ℕ} {k : ℕ} (pre : v <+: orderWord m k) :
    ∃ t, v ++ [max m (curlingNumberRev v.reverse)] <+: orderWord m t := by
  have mono {a b : ℕ} (h : a ≤ b) : orderWord m a <+: orderWord m b := by
    induction b,h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ b _ ih => exact ih.trans (List.prefix_append ..)
  have len := pre.length_le
  rw [order_size] at len
  have eq : v = orderWord m v.length :=
    (List.prefix_of_prefix_length_le pre (mono len) (by rw [order_size])).eq_of_length (by rw [order_size])
  refine ⟨v.length+1,?_⟩
  rw [orderWord,←eq]

/-- It is enough to copy an actual inverse-promotion stage at a promoted
boundary. All other digits, including the first digit after copying, are forced. -/
theorem refute_of_copying_promoted_stages
    (copy : ∀ m n, 0 < m →
      (∃ k, expanded m n <+: orderWord m k) →
      curlingNumberRev (orderWord (m+1) n).reverse < m+1 →
      ∃ k, wordCopies (expanded m n) (m+1) <+: orderWord m k) :
    ¬ (¬ a157261.IsMultiplicative) := by
  apply refute_of_inverse_promotion
  intro m n hm
  induction n with
  | zero =>
    refine ⟨1,?_⟩
    simp [expanded,orderWord,curlingNumberRev]
  | succ n ih =>
    by_cases low : curlingNumberRev (orderWord (m+1) n).reverse < m+1
    · obtain ⟨k,h⟩ := copy m n hm ih low
      obtain ⟨t,ht⟩ := prefix_next_order m h
      rw [curl_expanded_all m n m hm] at ht
      refine ⟨t,?_⟩
      simpa [expanded,low,max_eq_left (Nat.le_of_lt low),max_eq_right (Nat.le_succ m)] using ht
    · obtain ⟨k,h⟩ := ih
      obtain ⟨t,ht⟩ := prefix_next_order m h
      have val := curl_expanded_all m n 0 hm
      simp only [wordCopies,List.append_nil] at val
      rw [val] at ht
      have hc : m+1 ≤ curlingNumberRev (orderWord (m+1) n).reverse := by omega
      refine ⟨t,?_⟩
      simpa [expanded,low,max_eq_right hc,max_eq_right (by omega : 1 ≤ curlingNumberRev (orderWord (m+1) n).reverse),
        max_eq_right (by omega : m ≤ curlingNumberRev (orderWord (m+1) n).reverse)] using ht

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem order_repeat_small (m n k j : ℕ) (y : List ℕ) (yn : y ≠ []) (small : j < k) :
    ¬ (wordCopies y k ++ [j]) <:+: orderWord m n := by
  have hk : 0 < k := by omega
  induction n with
  | zero =>
    intro h
    have := h.length_le
    simp [orderWord] at this
  | succ n ih =>
    rw [orderWord,List.infix_concat_iff]
    rintro (h | h)
    · obtain empty | ⟨t, eq, hs⟩ := List.suffix_concat_iff.mp h
      · simp at empty
      · obtain ⟨e, endval⟩ := List.append_singleton_inj.mp eq
        have lower := (le_curl_iff_suffix _ hk).mpr ⟨y,yn,e ▸ hs⟩
        omega
    · exact ih h

/-- If a period occurs k+1 consecutive times in a genuine word at any order,
each symbol inside that period is at least k. -/
theorem small_digit_forbids_power (m n k x : ℕ) (y : List ℕ) (mem : x ∈ y) (low : x < k) :
    ¬ wordCopies y (k+1) <:+: orderWord m n := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  intro hit
  let z := (x::v) ++ u
  have eq : u ++ (wordCopies z k ++ [x]) ++ v = wordCopies (u ++ x::v) (k+1) := by
    simp only [wordCopies, List.append_assoc]
    change u ++ (wordCopies ((x::v) ++ u) k ++ (x::v)) =
      u ++ ((x::v) ++ wordCopies (u ++ x::v) k)
    rw [copies_rotate]
  apply order_repeat_small m n k x z (by simp [z]) low
  apply List.IsInfix.trans _ hit
  exact ⟨u,v,eq⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private theorem order_mono {a b : ℕ} (m : ℕ) (ab : a ≤ b) :
    orderWord m a <+: orderWord m b := by
  induction b,ab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => exact ih.trans (List.prefix_append ..)

private theorem order_at_length (m t : ℕ) (v : List ℕ) (pre : v <+: orderWord m t) :
    v = orderWord m v.length := by
  have len := pre.length_le
  rw [order_size] at len
  exact (List.prefix_of_prefix_length_le pre (order_mono m len) (by rw [order_size])).eq_of_length (by rw [order_size])

/-- A suffix starting with the floor symbol can increase its curling number
when viewed inside a longer genuine prefix only up to the threshold m+1. -/
theorem interior_curl_bound (m t : ℕ) (B L : List ℕ)
    (real : B ++ (m::L) = orderWord m t) :
    curlingNumberRev (B ++ (m::L)).reverse ≤ max (m+1) (curlingNumberRev (m::L).reverse) := by
  by_contra! bad
  let k := curlingNumberRev (B ++ (m::L)).reverse
  change max (m+1) (curlingNumberRev (m::L).reverse) < k at bad
  obtain ⟨y,hy,h⟩ := (le_curl_iff_suffix (B ++ (m::L)) (by omega : 0 < k)).mp le_rfl
  by_cases mem : m ∈ y
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hj,real] at h
    exact small_digit_forbids_power m t j m y mem (by omega) h.isInfix
  · have tail := suffix_past_delimiter m B L _ (subword_copies_free m y mem k) h
    have ck := (le_curl_iff_suffix (m::L) (by omega : 0 < k)).mpr
      ⟨y,hy,tail.trans (List.suffix_cons m L)⟩
    omega

private theorem extend_copy (m s b : ℕ) (W D C : List ℕ) (old : W = orderWord m b)
    (block : D = orderWord m s) (inside : W ++ D <+: C)
    (weak : ∀ V, V ++ [m] <+: C → curlingNumberRev V.reverse ≤ m) :
    W ++ D = orderWord m (b+s) := by
  have go (i : ℕ) (hi : i ≤ s) : W ++ orderWord m i = orderWord m (b+i) := by
    induction i with
    | zero => simpa [orderWord] using old
    | succ i ih =>
      have prev := ih (by omega)
      let v := orderWord m i
      let a := max m (curlingNumberRev v.reverse)
      have base : W ++ (v ++ [a]) <+: C := by
        apply List.IsPrefix.trans _ inside
        apply (List.prefix_append_right_inj W).mpr
        rw [block]
        exact order_mono m hi
      have eq : max m (curlingNumberRev (W++v).reverse) = a := by
        by_cases small : a = m
        · rw [small] at base ⊢
          exact max_eq_left (weak (W++v) (by simpa [List.append_assoc] using base))
        · have ip : 0 < i := by
            by_contra! iz
            have : i=0 := by omega
            simp [a,v,this,orderWord,curlingNumberRev] at small
          have first : [m] <+: v := by
            have p := order_mono m (show 1 ≤ i by omega)
            simpa [orderWord,curlingNumberRev,v] using p
          obtain ⟨L,hL⟩ := first
          have dec : m::L = v := hL
          have bound := interior_curl_bound m (b+i) W L (by rw [dec]; exact prev)
          rw [dec] at bound
          have lo := curl_suffix_mono (List.suffix_append W v)
          dsimp [a] at small ⊢
          omega
      rw [←Nat.add_assoc]
      conv_rhs => rw [orderWord,←prev]
      change W ++ (v ++ [a]) = (W ++ v) ++ [max m (curlingNumberRev (W++v).reverse)]
      rw [eq,List.append_assoc]
  rw [block]
  exact go s le_rfl

/-- For every order and number of copies, consistency at the floor symbols
alone forces the entire copied word to follow the curling-number recurrence. -/
theorem copies_authentic_of_weak_markers (m s r : ℕ)
    (weak : ∀ V, V ++ [m] <+: wordCopies (orderWord m s) r → curlingNumberRev V.reverse ≤ m) :
    wordCopies (orderWord m s) r = orderWord m (r*s) := by
  induction r with
  | zero => simp [wordCopies,orderWord]
  | succ r ih =>
    let D := orderWord m s
    have pre : wordCopies D r <+: wordCopies D (r+1) := by rw [copies_snoc]; exact List.prefix_append ..
    have old := ih (fun V hv => weak V (hv.trans pre))
    have h := extend_copy m s (r*s) (wordCopies D r) D (wordCopies D (r+1)) old rfl
      (by rw [copies_snoc]) weak
    simpa only [copies_snoc D r,Nat.succ_mul,D] using h

theorem refute_of_weak_promoted_markers
    (weak : ∀ m n, 0 < m → (∃ k, expanded m n <+: orderWord m k) →
      curlingNumberRev (orderWord (m+1) n).reverse < m+1 →
      ∀ V, V ++ [m] <+: wordCopies (expanded m n) (m+1) → curlingNumberRev V.reverse ≤ m) :
    ¬ (¬ a157261.IsMultiplicative) := by
  apply refute_of_copying_promoted_stages
  intro m n hm real low
  obtain ⟨k,pre⟩ := real
  have eq := order_at_length m k _ pre
  have matchWord := copies_authentic_of_weak_markers m (expanded m n).length (m+1)
    (by rw [←eq]; exact weak m n hm ⟨k,pre⟩ low)
  rw [←eq] at matchWord
  exact ⟨(m+1) * (expanded m n).length, by rw [matchWord]⟩

end OMA.S_oeis_a157261
namespace OMA.S_oeis_a157261

private structure StageGeometry (m n J : ℕ) (F : ℕ → List ℕ) : Prop where
  word : expanded m n = radixFront m F ((m+1)^J)
  top : F J = orderWord (m+1) n
  grow : ∀ e < J, (F e).length < (F (e+1)).length
  pos : ∀ e ≤ J, F e ≠ []
  free : ∀ e, m ∉ F e
  weak : ∀ e < J, curlingNumberRev (F e).reverse ≤ m

private theorem wordCopies_single (m r : ℕ) : wordCopies [m] r = List.replicate r m := by
  induction r <;> simp_all [wordCopies,List.replicate_succ]

private theorem finite_stage_geometry (m n : ℕ) (hm : 0 < m) :
    ∃ J F, StageGeometry m (n+1) J F := by
  induction n with
  | zero =>
    let F := fun _ : ℕ => [m+1]
    refine ⟨0,F,?_,?_,by omega,?_,?_,by omega⟩
    · rw [expanded]
      simp only [orderWord,curlingNumberRev]
      change wordCopies [m] (m+1) ++ [m+1] = radixFront m F ((m+1)^0)
      rw [wordCopies_single]
      simp [radixFront,F]
    · simp [F,orderWord,curlingNumberRev]
    · simp [F]
    · simp [F]
  | succ n ih =>
    obtain ⟨J,F,old⟩ := ih
    let W := orderWord (m+1) (n+1)
    let c := curlingNumberRev W.reverse
    let x := max (m+1) c
    let T := W ++ [x]
    have top : F J = W := old.top
    have tnext : orderWord (m+1) (n+1+1) = T := rfl
    have long : (F J).length < T.length := by simp [T,←top]
    have tfree : m ∉ T := by rw [←tnext]; exact order_avoids_floor m _
    by_cases low : c < m+1
    · let G := fun e => if e=J+1 then T else F e
      have agree (e : ℕ) (h : e ≤ J) : G e = F e := by simp [G,show e ≠ J+1 by omega]
      have newtop : G (J+1) = T := by simp [G]
      refine ⟨J+1,G,?_,newtop.trans tnext.symm,?_,?_,?_,?_⟩
      · have step := front_promote_payload m J hm F G x (fun e h => (agree e h).symm)
          (by rw [newtop,top])
        change (if c < m+1 then _ else _) ++ [x] = _
        rw [if_pos low,old.word,step]
      · intro e he
        by_cases lt : e < J
        · rw [agree e lt.le,agree (e+1) (by omega)]
          exact old.grow _ lt
        · have eq : e=J := by omega
          subst e
          rw [agree J le_rfl,newtop]
          exact long
      · intro e he
        rcases Nat.lt_or_eq_of_le he with lt | eq
        · rw [agree e (by omega)]
          exact old.pos e (by omega)
        · rw [eq,newtop]
          simp [T]
      · intro e
        by_cases eq : e=J+1
        · simpa [G,eq] using tfree
        · simpa [G,eq] using old.free e
      · intro e he
        rw [agree e (by omega)]
        rcases Nat.lt_or_eq_of_le (show e≤J by omega) with lt | eq
        · exact old.weak e lt
        · rw [eq,top]
          exact Nat.le_of_lt_succ low
    · let G := fun e => if e=J then T else F e
      have agree (e : ℕ) (h : e ≠ J) : G e = F e := by simp [G,h]
      have newtop : G J = T := by simp [G]
      refine ⟨J,G,?_,newtop.trans tnext.symm,?_,?_,?_,?_⟩
      · have step := front_append_payload m J hm F G [x] (fun e h => (agree e h.ne).symm)
          (by rw [newtop,top])
        change (if c < m+1 then _ else _) ++ [x] = _
        rw [if_neg low,old.word,step]
      · intro e he
        rw [agree e he.ne]
        by_cases last : e+1=J
        · rw [last,newtop]
          have earlier := old.grow e he
          rw [last] at earlier
          exact earlier.trans long
        · rw [agree _ last]
          exact old.grow e he
      · intro e he
        rcases Nat.lt_or_eq_of_le he with lt | eq
        · rw [agree e lt.ne]
          exact old.pos e lt.le
        · rw [eq,newtop]
          simp [T]
      · intro e
        by_cases eq : e=J
        · simpa [G,eq] using tfree
        · simpa [G,eq] using old.free e
      · intro e he
        rw [agree e he.ne]
        exact old.weak e he

/-- At every actual or hypothetical promotion stage, every prospective cut
before the next floor symbol has curling number at most that floor. -/
theorem weak_expanded_markers (m n : ℕ) (hm : 0 < m)
    (low : curlingNumberRev (orderWord (m+1) n).reverse < m+1)
    (v : List ℕ) (pre : v ++ [m] <+: wordCopies (expanded m n) (m+1)) :
    curlingNumberRev v.reverse ≤ m := by
  cases n with
  | zero =>
    have len := pre.length_le
    simp [expanded,length_copies] at len
    by_contra! h
    obtain ⟨y,hy,p⟩ := (le_curlingNumberRev_iff _ (show 0 < m+1 by omega)).mp h
    have l := p.length_le
    simp only [length_copies,List.length_reverse] at l
    have lower := Nat.le_mul_of_pos_right (m+1) (List.length_pos_iff.mpr hy)
    omega
  | succ n =>
    obtain ⟨J,F,G⟩ := finite_stage_geometry m n hm
    let E := ceilingPayload J F
    have e_eq (e : ℕ) (le : e ≤ J) : E e = F e := by simp [E,ceilingPayload,min_eq_left le]
    have same := front_le_ceiling m J ((m+1)^J) hm le_rfl F
    have repeated := front_completed_copies m J (m+1) hm le_rfl F
    rw [same,←G.word,←pow_succ'] at repeated
    rw [←repeated] at pre
    apply finite_radix_before_floor m _ J hm le_rfl E _ _ _ _ v pre
    · intro e he
      rw [e_eq e he.le,e_eq (e+1) (by omega)]
      exact G.grow e he
    · intro e he
      rw [e_eq e he]
      exact G.pos e he
    · intro e
      exact G.free _
    · intro e he
      rw [e_eq e he]
      rcases Nat.lt_or_eq_of_le he with lt | eq
      · exact G.weak e lt
      · rw [eq,G.top]
        exact Nat.le_of_lt_succ low

theorem a157261_multiplicative : a157261.IsMultiplicative := by
  apply not_not.mp
  apply refute_of_weak_promoted_markers
  intro m n hm _ low v pre
  exact weak_expanded_markers m n hm low v pre

end OMA.S_oeis_a157261

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a157261.main) :=
  fun h => h OMA.S_oeis_a157261.a157261_multiplicative
