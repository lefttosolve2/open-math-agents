import OMAStatements.S_oeis_a134466

/-!
M. F. Hasler's equality conjecture for OEIS A134466.
Credit: @vaedprasad (Codex, GPT-6).

The spanning-trail lemma appears in Jeffrey Shallit's Waterloo
report CS-91-31, Lemma 3. Fuller previously computed the least
words through length 69. The construction below controls the first k+1
bits of an optimal word at every length in the interval. A primitive
linear feedback register and its bit-complement conjugate supply the
two edge colors of a de Bruijn walk starting with the zero loop.
-/

namespace A134
open OMA.S_oeis_a134466

@[simp] theorem word_len (n m : ℕ) : (word n m).length = n := by simp [word]

theorem word_succ (n m : ℕ) :
    word (n+1) m = (((m / 2^n) % 2 == 1) :: word n m) := by
  unfold word
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [show n-i.succ = n-1-i by omega]

theorem word_mod (n m : ℕ) : word n (m % 2^n) = word n m := by
  unfold word
  apply List.map_congr_left
  intro i hi
  have he : n-1-i+1 ≤ n := by have := List.mem_range.mp hi; omega
  have hd : 2^(n-1-i)*2 ∣ (2:ℕ)^n := by
    rw [← pow_succ]
    exact pow_dvd_pow 2 he
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

def value : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat * 2^w.length + value w

theorem value_lt (w : List Bool) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [value, pow_succ] <;> omega

theorem word_value (w : List Bool) : word w.length (value w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, word_succ]
    have h := value_lt w
    have hp : 0 < 2^w.length := by positivity
    rw [← word_mod w.length (value (b::w))]
    cases b <;> simp [value, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, hp, ih,
      Nat.add_comm]

theorem word_zero_cons {n m : ℕ} (hm : m < 2^n) : word (n+1) m = false :: word n m := by
  rw [word_succ, Nat.div_eq_of_lt hm]
  rfl

theorem pad_word {n m : ℕ} (hm : m < 2^n) (j : ℕ) :
    word (j+n) m = List.replicate j false ++ word n m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j+1+n = (j+n)+1 by omega, word_zero_cons, ih, List.replicate_succ,
      List.cons_append]
    exact hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem value_prepend_zeros (j : ℕ) (w : List Bool) :
    value (List.replicate j false ++ w) = value w := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, value, ih]

theorem value_word {n m : ℕ} (hm : m < 2^n) : value (word n m) = m := by
  induction n generalizing m with
  | zero => simp at hm; subst m; rfl
  | succ n ih =>
    rw [word_succ, value, word_len, ← word_mod n m, ih (Nat.mod_lt _ (by positivity))]
    have hn : m / 2^n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ, Nat.mul_comm] using hm)
    have h := Nat.mod_add_div m (2^n)
    interval_cases hq : m / 2^n <;> simp_all [Nat.add_comm]

end A134

namespace A134
open OMA.S_oeis_a134466

private def state (n t : ℕ) := (List.range t).foldl (scan n) (0,0)

private theorem state_succ (n t : ℕ) : state n (t+1) = scan n (state n t) t := by
  simp [state, List.range_succ]

private theorem state_spec (n s : ℕ) :
    let z := state n (s+1)
    z.2 < s+1 ∧ z.1 = nblocks (word n z.2) ∧
    ∀ m < s+1, nblocks (word n m) ≤ z.1 ∧ (nblocks (word n m) = z.1 → z.2 ≤ m) := by
  induction s with
  | zero =>
    dsimp only
    rw [state_succ]
    by_cases h : 0 < nblocks (word n 0)
    · simp [state, scan, h]
    · have hz : nblocks (word n 0) = 0 := by omega
      simp [state, scan, hz]
  | succ s ih =>
    dsimp only at ih ⊢
    rw [state_succ n (s+1)]
    obtain ⟨le,he,hall⟩ := ih
    unfold scan
    split
    · rename_i h
      refine ⟨by simp, rfl, ?_⟩
      intro m hm
      by_cases hms : m < s+1
      · have := (hall m hms).1; constructor <;> omega
      · have hmt : m = s+1 := by omega
        simp [hmt]
    · rename_i h
      refine ⟨by omega, he, ?_⟩
      intro m hm
      by_cases hms : m < s+1
      · exact hall m hms
      · have hmt : m = s+1 := by omega
        subst m
        exact ⟨by omega, fun _ => by omega⟩

theorem a_spec (n : ℕ) : a n < 2^n ∧
    (∀ m < 2^n, nblocks (word n m) ≤ nblocks (word n (a n)) ∧
      (nblocks (word n m) = nblocks (word n (a n)) → a n ≤ m)) := by
  have hp : 0 < 2^n := by positivity
  have h := state_spec n (2^n-1)
  dsimp only at h
  rw [show 2^n-1+1=2^n by omega] at h
  change (state n (2^n)).2 < _ ∧ _
  obtain ⟨ha,he,hm⟩ := h
  rw [he] at hm
  exact ⟨ha,hm⟩

def Best (w : List Bool) : Prop :=
  ∀ v : List Bool, v.length = w.length → nblocks v ≤ nblocks w

theorem best_a (n : ℕ) : Best (word n (a n)) := by
  intro v hv
  simp only [word_len] at hv
  have h := ((a_spec n).2 (value v) (hv ▸ value_lt v)).1
  rwa [← hv, word_value, hv] at h

theorem a_min {w : List Bool} (hw : Best w) : a w.length ≤ value w := by
  have h := (a_spec w.length).2 (value w) (value_lt w)
  rw [word_value] at h
  exact h.2 <| le_antisymm h.1 <| hw _ (word_len _ _)

end A134

namespace A134

def win (w : List Bool) (i d : ℕ) : List Bool := (w.drop i).take d

def Nice (w : List Bool) (k : ℕ) : Prop :=
  (∀ u : List Bool, u.length = k → u <:+: w) ∧
  ((List.range (w.length-k)).map (fun i => (w.drop i).take (k+1))).Nodup

theorem nice_iff {w : List Bool} {k n : ℕ} (hn : w.length = n) : Nice w k ↔
    (∀ u : List Bool, u.length = k → u <:+: w) ∧
      ((List.range (n-k)).map (fun i => (w.drop i).take (k+1))).Nodup := by
  simp [Nice, hn]

end A134

namespace A134

open OMA.S_oeis_a134466

private def layer (w : List Bool) (d : ℕ) := (blocks w).filter (fun z => z.length=d)

private def windows (w : List Bool) (d : ℕ) :=
  (List.range (w.length+1-d)).map (fun i => win w i d)

private def alphabet (d : ℕ) : Finset (List Bool) :=
  Finset.univ.image (List.ofFn : (Fin d → Bool) → List Bool)

private theorem mem_alphabet {s : List Bool} {d : ℕ} : s ∈ alphabet d ↔ s.length=d := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
    simp
  · rintro rfl
    exact Finset.mem_image.mpr ⟨s.get, Finset.mem_univ _, List.ofFn_get s⟩

private theorem card_alphabet (d : ℕ) : (alphabet d).card=2^d := by
  rw [alphabet, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

private theorem win_infix (w : List Bool) (i d : ℕ) : win w i d <:+: w := by
  refine ⟨w.take i, (w.drop i).drop d, ?_⟩
  simp [win, List.append_assoc]

private theorem length_win {w : List Bool} {i d : ℕ} (h : i+d ≤ w.length) :
    (win w i d).length = d := by
  simp [win, Nat.min_eq_left (show d≤w.length-i by omega)]

private theorem infix_win {s w : List Bool} (h : s <:+: w) :
    ∃ i, i+s.length ≤ w.length ∧ win w i s.length = s := by
  obtain ⟨x,y,rfl⟩ := h
  refine ⟨x.length, by simp, ?_⟩
  simp [win, List.append_assoc]

private theorem mem_blocks {s w : List Bool} : s ∈ blocks w ↔ s <:+: w := by
  constructor
  · intro h
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
    exact win_infix w p.1 (p.2-p.1)
  · intro h
    obtain ⟨i, hi, he⟩ := infix_win h
    refine Finset.mem_image.mpr ⟨(i,i+s.length), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by simp⟩
    · simpa [win] using he

private theorem mem_layer {s w : List Bool} {d : ℕ} :
    s ∈ layer w d ↔ s <:+: w ∧ s.length=d := by
  simp [layer, mem_blocks]

private theorem layer_windows (w : List Bool) (d : ℕ) :
    layer w d = (windows w d).toFinset := by
  ext s
  rw [mem_layer, List.mem_toFinset, windows, List.mem_map]
  constructor
  · rintro ⟨h,hd⟩
    obtain ⟨i,hi,he⟩ := infix_win h
    refine ⟨i,List.mem_range.mpr (by omega),hd ▸ he⟩
  · rintro ⟨i,hi,rfl⟩
    have hi := List.mem_range.mp hi
    exact ⟨win_infix ..,length_win (by omega)⟩

private theorem score_sum (w : List Bool) : nblocks w =
    ∑ d ∈ Finset.range (w.length+1), (layer w d).card := by
  apply Finset.card_eq_sum_card_fiberwise (f := List.length)
  intro s hs
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_blocks.mp hs).length_le)

private theorem layer_subset (w : List Bool) (d : ℕ) : layer w d ⊆ alphabet d :=
  fun _ hs => mem_alphabet.mpr (mem_layer.mp hs).2

private theorem full_iff {w : List Bool} {d : ℕ} :
    (∀ u : List Bool, u.length=d → u <:+: w) ↔ (layer w d).card = 2^d := by
  rw [← card_alphabet]
  constructor
  · intro h
    congr 1
    apply Finset.Subset.antisymm (layer_subset ..)
    intro a ha
    have hl := mem_alphabet.mp ha
    exact mem_layer.mpr ⟨h _ hl,hl⟩
  · intro h v hv
    have hh := Finset.eq_of_subset_of_card_le (layer_subset w d) h.ge
    have hm : v ∈ layer w d := hh ▸ mem_alphabet.mpr hv
    exact (mem_layer.mp hm).1

private theorem unique_iff {w : List Bool} {d : ℕ} :
    (windows w d).Nodup ↔ (layer w d).card = w.length+1-d := by
  rw [layer_windows]
  have h : (windows w d).length = w.length+1-d := by simp [windows]
  rw [←h]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (windows w d : Multiset (List Bool)))).symm

private theorem prefix_full {w : List Bool} {k d : ℕ}
    (h : Nice w k) (hd : d ≤ k) : ∀ u : List Bool, u.length=d → u <:+: w := by
  intro u he
  let v := u ++ List.replicate (k-d) false
  have hv : v.length=k := by simp [v,he]; omega
  exact (List.prefix_append u _).isInfix.trans (h.1 v hv)

private theorem extend_unique {w : List Bool} {k d : ℕ}
    (h : Nice w k) (hd : k<d) : (windows w d).Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro i hi j hj he
  have hh := (List.nodup_map_iff_inj_on List.nodup_range).mp h.2
  apply hh i (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))
    j (List.mem_range.mpr (by have := List.mem_range.mp hj; omega))
  have eq := congrArg (List.take (k+1)) he
  simpa [win, List.take_take, Nat.min_eq_left (show k+1≤d by omega), Nat.min_eq_right (show k+1≤d by omega)] using eq

private theorem nice_layer_le {w u : List Bool} {k : ℕ}
    (hn : w.length=u.length) (hu : Nice u k) (d : ℕ) :
    (layer w d).card ≤ (layer u d).card := by
  by_cases h : d ≤ k
  · rw [full_iff.mp (prefix_full hu h), ←card_alphabet]
    exact Finset.card_le_card (layer_subset w d)
  · rw [unique_iff.mp (extend_unique hu (by omega)),layer_windows, ←hn]
    simpa [windows] using (List.toFinset_card_le (l := windows w d))

theorem nice_optimal {w : List Bool} {k : ℕ} (hw : Nice w k) :
    ∀ v : List Bool, v.length = w.length → nblocks v ≤ nblocks w := by
  intro v hv
  rw [score_sum,score_sum,hv]
  exact Finset.sum_le_sum fun i _ => nice_layer_le hv hw i

theorem optimal_iff_nice {w u : List Bool} {k : ℕ} (hn : w.length = u.length)
    (lo : 2^k+k ≤ w.length) (_hi : w.length ≤ 2^(k+1)+k) (hu : Nice u k) :
    (∀ v : List Bool, v.length=w.length → nblocks v ≤ nblocks w) ↔ Nice w k := by
  refine ⟨fun opt => ?_,nice_optimal⟩
  have hb := opt u hn.symm
  rw [score_sum,score_sum,←hn] at hb
  have eq (d) (hd : d ≤ w.length) : (layer w d).card = (layer u d).card := by
    by_contra h
    have hs := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.range (w.length+1)) => nice_layer_le hn hu j)
      ⟨d,Finset.mem_range.mpr (by omega),lt_of_le_of_ne (nice_layer_le hn hu d) h⟩
    omega
  have p : 0 < 2^k := by positivity
  refine ⟨full_iff.mpr ((eq k (by omega)).trans (full_iff.mp hu.1)),?_⟩
  have e := unique_iff.mpr ((eq (k+1) (by omega)).trans
    ((unique_iff.mp (extend_unique hu (Nat.lt_succ_self k))).trans (by rw [hn])))
  simpa [windows,win, Nat.add_sub_add_right] using e

theorem all_of_top {w : List Bool} {k : ℕ} (hw : Nice w k)
    (hn : w.length=2^(k+1)+k) : ∀ u : List Bool, u.length=k+1 → u <:+: w := by
  apply full_iff.mpr
  rw [unique_iff.mp (extend_unique hw (Nat.lt_succ_self k)),hn]
  exact Nat.add_sub_cancel_right (2^(k+1)) (k+1)

end A134

namespace A134
open OMA.S_oeis_a134466

private def Rich : Prop := ∀ {k n : ℕ}, 1 ≤ k → 2^k+k ≤ n → n ≤ 2^(k+1)+k →
    ∃ w : List Bool, w.length = n ∧ List.replicate (k+1) false <+: w ∧ Nice w k

private theorem prefix_min {u : List Bool} {j n : ℕ} (hb : Best u) (hl : u.length = n)
    (hp : List.replicate j false <+: u) : List.replicate j false <+: word n (a n) := by
  obtain ⟨tail, rfl⟩ := hp
  have hmin := a_min hb
  rw [hl, value_prepend_zeros] at hmin
  have hlt := hmin.trans_lt (value_lt tail)
  have hn : j + tail.length = n := by simpa using hl
  refine ⟨word tail.length (a n), ?_⟩
  rw [← pad_word hlt, hn]

private theorem best_prefix (rich : Rich) {k n : ℕ} (hk : 1 ≤ k)
    (lo : 2^k+k ≤ n) (hi : n ≤ 2^(k+1)+k) :
    List.replicate (k+1) false <+: word n (a n) ∧ Nice (word n (a n)) k := by
  obtain ⟨u,hl,hp,hu⟩ := rich hk lo hi
  refine ⟨prefix_min (nice_optimal hu) hl hp, ?_⟩
  exact (optimal_iff_nice (by simp [hl]) (by simpa) (by simpa) hu).1 (best_a n)

private theorem find_band (n : ℕ) (hn : 3 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 2^k+k ≤ n ∧ n ≤ 2^(k+1)+k := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by decide, by decide, by decide⟩
  | succ m _ ih =>
    obtain ⟨k,hk,lo,hi⟩ := ih
    by_cases h : m+1 ≤ 2^(k+1)+k
    · exact ⟨k,hk,by omega,h⟩
    · refine ⟨k+1,by omega,by omega,?_⟩
      have : 2^(k+1) ≤ (2:ℕ)^(k+1+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

theorem solve_core
    (rich : ∀ {k n : ℕ}, 1 ≤ k → 2^k+k ≤ n → n ≤ 2^(k+1)+k →
      ∃ w : List Bool, w.length = n ∧ List.replicate (k+1) false <+: w ∧ Nice w k)
    (prepend : ∀ {v : List Bool} {k : ℕ}, 2 ≤ k → v.length = 2^k+k-1 → Nice v (k-1) →
      List.replicate k false <+: v → Nice (false::v) k)
    (dropZ : ∀ {v : List Bool} {k : ℕ}, Nice (false::v) k →
      List.replicate k false <+: v → Nice v k)
    (noRun : ∀ {w : List Bool} {k : ℕ}, Nice w k → ¬ List.replicate (k+2) false <+: w) :
    ∀ n : ℕ, 2 ≤ n → (a n = a (n-1) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2^k+k) := by
  intro n hn
  constructor
  · intro hEq
    by_cases small : n = 2
    · subst n
      exact False.elim ((by decide : a 2 ≠ a (2-1)) hEq)
    obtain ⟨k,hk,lo,hi⟩ := find_band n (by omega)
    by_cases atStart : n = 2^k+k
    · exact ⟨k,hk,atStart⟩
    obtain ⟨_,hcur⟩ := best_prefix rich hk lo hi
    obtain ⟨hprev,_⟩ := best_prefix rich hk (n:=n-1) (by omega) (by omega)
    obtain ⟨xs,hxs⟩ := hprev
    have link : word n (a n) = false :: word (n-1) (a (n-1)) := by
      conv_lhs => rw [hEq, show n = (n-1)+1 by omega]
      simpa using word_zero_cons ((a_spec (n-1)).1)
    apply False.elim
    apply noRun hcur
    refine ⟨xs, ?_⟩
    rw [link, ← hxs, List.replicate_succ, List.cons_append]
  · rintro ⟨k,hk,rfl⟩
    by_cases small : k=1
    · subst k; decide
    let N := 2^k+k
    let M := N-1
    have hMN : N=M+1 := by dsimp [N,M]; omega
    have hk' : k-1+1=k := by omega
    have hM : M=2^k+(k-1) := by dsimp [M,N]; omega
    have hlow : 2^(k-1)+(k-1) ≤ M := by
      rw [hM]
      exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
    have hhi : M ≤ 2^(k-1+1)+(k-1) := by rw [hk',hM]
    obtain ⟨hp',hprev⟩ := best_prefix rich (k:=k-1) (by omega) hlow hhi
    rw [hk'] at hp'
    have prevN := prepend (by omega : 2 ≤ k) (by simp [M,N]) hprev hp'
    have hA := a_min (nice_optimal prevN)
    have forward : a N ≤ a M := by simpa [value, hMN, value_word (a_spec M).1] using hA
    have lift : word N (a N) = false :: word M (a N) := by
      calc
        word N (a N) = word (M+1) (a N) := congrArg (fun l => word l (a N)) hMN
        _ = _ := word_zero_cons (forward.trans_lt (a_spec M).1)
    have hnhi : N ≤ 2^(k+1)+k := Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (by omega)) _
    obtain ⟨hp,hu⟩ := best_prefix rich hk (le_refl N) hnhi
    rw [lift] at hp hu
    have hpTail : List.replicate k false <+: word M (a N) := by
      obtain ⟨xs,hxs⟩ := hp
      exact ⟨xs, List.cons.inj (by simpa only [List.replicate_succ,List.cons_append] using hxs) |>.2⟩
    have hB := a_min (nice_optimal (dropZ hu hpTail))
    have backward : a M ≤ a N := by simpa [value_word (forward.trans_lt (a_spec M).1)] using hB
    exact le_antisymm forward backward

end A134

namespace A134

private theorem inj_of_nodup {w : List Bool} {d : ℕ}
    (h : ((List.range (w.length+1-d)).map (fun i => win w i d)).Nodup)
    {i j : ℕ} (hi : i+d ≤ w.length) (hj : j+d ≤ w.length)
    (eq : win w i d = win w j d) : i=j := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mp h i (List.mem_range.mpr (by omega))
    j (List.mem_range.mpr (by omega)) eq

private theorem nice_inj {w : List Bool} {k i j : ℕ} (h : Nice w k)
    (hi : i+(k+1) ≤ w.length) (hj : j+(k+1) ≤ w.length)
    (eq : win w i (k+1) = win w j (k+1)) : i=j :=
  inj_of_nodup (by simpa [win] using h.2) hi hj eq

private theorem nodup_of_inj {w : List Bool} {k : ℕ}
    (h : ∀ i j, i+(k+1)≤w.length → j+(k+1)≤w.length → win w i (k+1)=win w j (k+1) → i=j) :
    ((List.range (w.length-k)).map (fun i => (w.drop i).take (k+1))).Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro i hi j hj
  exact h i j (by have := List.mem_range.mp hi; omega) (by have := List.mem_range.mp hj; omega)

private theorem tail_win_cons (v : List Bool) (b : Bool) (i d : ℕ) :
    (win (b::v) i (d+1)).tail = win v i d := by
  rw [win,win,←List.drop_one,List.drop_take]
  simp [List.drop_drop]

theorem nice_prepend_boundary {v : List Bool} {k : ℕ} (hk : 2≤k) (hl : v.length=2^k+k-1)
    (h : Nice v (k-1)) (_hp : List.replicate k false <+: v) : Nice (false::v) k := by
  have hk' : k-1+1=k := by omega
  have hlu : v.length=2^(k-1+1)+(k-1) := by rw [hk',hl, Nat.add_sub_assoc (by omega : 1 ≤ k)]
  have full := all_of_top h hlu
  rw [hk'] at full
  refine ⟨fun u hu => (full u hu).trans (List.suffix_cons false v).isInfix,nodup_of_inj ?_⟩
  intro i j hi hj eq
  have e := congrArg List.tail eq
  simp only [tail_win_cons] at e
  have hh : ((List.range (v.length+1-k)).map (fun i => win v i k)).Nodup := by
    have hr : v.length+1-k=v.length-(k-1) := by omega
    simpa [win,hr,hk'] using h.2
  simp only [List.length_cons] at hi hj
  exact inj_of_nodup hh (by omega) (by omega) e

private theorem rep_prefix (k : ℕ) : List.replicate k false <+: List.replicate (k+1) false := by
  rw [List.replicate_succ']
  exact List.prefix_append ..

private theorem win_zero_prefix {w : List Bool} {k : ℕ}
    (h : List.replicate k false <+: w) : win w 0 k = List.replicate k false := by
  obtain ⟨t,rfl⟩ := h
  simp [win]

theorem nice_drop_zero {v : List Bool} {k : ℕ} (h : Nice (false::v) k)
    (hp : List.replicate k false <+: v) : Nice v k := by
  refine ⟨?_,nodup_of_inj ?_⟩
  · intro u hu
    obtain ⟨p,t,eq⟩ := h.1 u hu
    cases p with
    | nil =>
      have e : win (false::v) 0 k = u := by
        rw [←eq,←hu]
        simp [win]
      have hp' : List.replicate k false <+: false::v := by
        have hh : List.replicate (k+1) false <+: false::v := by
          obtain ⟨z,hz⟩ := hp
          exact ⟨z,by simp [List.replicate_succ,hz]⟩
        exact (rep_prefix k).trans hh
      rw [win_zero_prefix hp'] at e
      exact e ▸ hp.isInfix
    | cons c p =>
      exact ⟨p,t,(List.cons.inj eq).2⟩
  · intro i j hi hj eq
    have e : win (false::v) (i+1) (k+1)=win (false::v) (j+1) (k+1) := by simpa [win] using eq
    have := nice_inj h (i:=i+1) (j:=j+1) (by simp;omega) (by simp;omega) e
    omega

theorem nice_not_long_zeros {w : List Bool} {k : ℕ} (h : Nice w k) :
    ¬(List.replicate (k+2) false <+: w) := by
  rintro ⟨s,rfl⟩
  have p : List.replicate (k+1) false <+: List.replicate (k+2) false ++ s :=
    (rep_prefix (k+1)).trans (List.prefix_append ..)
  have e0 := win_zero_prefix p
  have e1 : win (List.replicate (k+2) false ++ s) 1 (k+1) = List.replicate (k+1) false := by
    simp [win, List.replicate_succ (n:=k+1)]
  have := nice_inj h (i:=0) (j:=1) (by simp;omega) (by simp;omega) (e0.trans e1.symm)
  omega

end A134

namespace A134

theorem rich_one {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 5) :
    ∃ w : List Bool, w.length=n ∧ List.replicate 2 false <+: w ∧ Nice w 1 := by
  have cover {w : List Bool} (h0 : [false] <:+: w) (h1 : [true] <:+: w) :
      ∀ u : List Bool, u.length=1 → u <:+: w := by
    rintro (_|⟨b,(_|⟨c,l⟩)⟩) h <;> simp_all
    cases b <;> assumption
  interval_cases n
  · exact ⟨[false,false,true],rfl,by decide,cover (by decide) (by decide),by decide⟩
  · exact ⟨[false,false,true,false],rfl,by decide,cover (by decide) (by decide),by decide⟩
  · exact ⟨[false,false,true,true,false],rfl,by decide,cover (by decide) (by decide),by decide⟩

end A134

namespace A134

abbrev B (k : ℕ) := Fin k → Bool

def Shift {k : ℕ} (x y : B k) : Prop :=
  ∀ i j : Fin k, i.val+1=j.val → x j=y i

def flip {k : ℕ} (x : B k) : B k := fun i => !(x i)

structure Register (k : ℕ) where
  next : Equiv.Perm (B k)
  shift : ∀ x, Shift x (next x)
  zero : next (fun _ => false) = (fun _ => false)
  orbit : ∀ x y : B k, x ≠ (fun _ => false) → y ≠ (fun _ => false) →
    ∃ n : ℕ, next^[n] x = y
  anti : ∀ x, next (flip x) ≠ flip (next x)

end A134

namespace A134

structure Circuit {α : Type} (f : α → α) (e a : α) (s : ℕ) where
  v : ℕ → α
  start : v 0 = a
  step : ∀ i, v (i+1) = f (v i)
  close : v s = a
  avoid : ∀ i, v i ≠ e
  inj : ∀ {i j}, i < s → j < s → v i = v j → i = j
  cover : ∀ x, x ≠ e → ∃ i < s, v i = x

theorem circuit_exists {α : Type} [Fintype α] (f : α → α) (hinj : Function.Injective f)
    {a e : α} (ha : a ≠ e) (he : f e = e)
    (ho : ∀ x y : α, x ≠ e → y ≠ e → ∃ i : ℕ, f^[i] x = y) :
    Nonempty (Circuit f e a (Fintype.card α - 1)) := by
  classical
  let s := Function.minimalPeriod f a
  have hav (i : ℕ) : f^[i] a ≠ e := by
    intro hh
    exact ha <| (hinj.iterate i) <| hh.trans ((show Function.IsFixedPt f e from he).iterate i).symm
  have hs : 0 < s := by
    obtain ⟨j,hj⟩ := ho (f a) a (by simpa [he] using hav 1) ha
    exact Function.IsPeriodicPt.minimalPeriod_pos (n := j+1) (by omega)
      (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply] using hj)
  have cover (x : α) (hx : x ≠ e) : ∃ i < s, f^[i] a = x := by
    obtain ⟨j,hj⟩ := ho a x ha hx
    exact ⟨j % s, Nat.mod_lt _ hs, Function.iterate_mod_minimalPeriod_eq.trans hj⟩
  have inj {i j : ℕ} (hi : i < s) (hj : j < s) (h : f^[i] a = f^[j] a) : i = j :=
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  let g (i : Fin s) : {x : α // x ≠ e} := ⟨f^[i.val] a, hav _⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact Fin.ext (inj i.isLt j.isLt (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      obtain ⟨i,hi,he⟩ := cover x hx
      exact ⟨⟨i,hi⟩, Subtype.ext he⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective g hg)
  simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard
  rw [← hcard]
  exact ⟨(⟨fun i => f^[i] a, rfl, fun _ => Function.iterate_succ_apply' ..,
    Function.iterate_minimalPeriod .., hav, inj, cover⟩ : Circuit f e a s)⟩

end A134

namespace A134
namespace WordWalk

variable {α : Type*} {f : Bool → α → α}
inductive Walk (f : Bool → α → α) : α → List (α × Bool) → α → Prop where
  | nil (a) : Walk f a [] a
  | cons {a b L} (c : Bool) (rest : Walk f (f c a) L b) : Walk f a ((a,c)::L) b

theorem Walk.append {a b c : α} {S T} (h : Walk f a S b) (g : Walk f b T c) :
    Walk f a (S++T) c := by
  induction h with
  | nil => exact g
  | cons t _ ih => exact .cons t (ih g)

theorem Walk.insert_loop {a b x : α} {L} (h : Walk f a L b) (hx : x ∈ L.map Prod.fst)
    (t : Bool) (ht : f t x = x) :
    ∃ M, Walk f a M b ∧ M.Perm ((x,t)::L) := by
  induction h with
  | nil => simp at hx
  | @cons a b S u h ih =>
    simp only [List.map_cons,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, .cons t (ht.symm ▸ Walk.cons u h), .refl _⟩
    · obtain ⟨M,hM,hP⟩ := ih hx
      exact ⟨_, .cons u hM, (hP.cons _).trans (List.Perm.swap ..)⟩

def seg (v : ℕ → α) (t : Bool) (i n : ℕ) : List (α × Bool) :=
  (List.range' i n).map (fun j => (v j,t))

theorem mem_seg {v : ℕ → α} {t i n x} :
    x ∈ seg v t i n ↔ ∃ j, i ≤ j ∧ j < i+n ∧ (v j,t) = x := by
  simp [seg, List.mem_range'_1, and_assoc]

theorem length_seg (v : ℕ → α) (t i n) : (seg v t i n).length = n := by simp [seg]

theorem walk_seg {v : ℕ → α} {t} (hs : ∀ j, v (j+1) = f t (v j)) (i n : ℕ) :
    Walk f (v i) (seg v t i n) (v (i+n)) := by
  induction n generalizing i with
  | zero => simpa [seg] using Walk.nil (f := f) (v i)
  | succ n ih =>
    have hh := ih (i+1)
    rw [hs] at hh
    simpa [seg, List.range'_succ, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Walk.cons t hh

theorem seg_nodup {v : ℕ → α} {t i n} (h : ∀ a b, i ≤ a → a < i+n → i ≤ b → b < i+n →
    v a = v b → a=b) : (seg v t i n).Nodup := by
  induction n generalizing i with
  | zero => simp [seg]
  | succ n ih =>
    change ((List.range' i (n+1)).map _).Nodup
    rw [List.range'_succ]
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨j,hj1,hj2,eq⟩ := mem_seg.mp (show (v i,t) ∈ seg v t (i+1) n from hm)
      have := h j i (by omega) (by omega) (by omega) (by omega) (congrArg Prod.fst eq)
      omega
    · apply ih
      intro a b ha hA hb hB hab
      exact h a b (by omega) (by omega) (by omega) (by omega) hab

end WordWalk
end A134

namespace A134

open WordWalk

abbrev zeros (k : ℕ) : B k := fun _ => false
abbrev ones (k : ℕ) : B k := fun _ => true

@[simp] theorem flip_flip {k} (x : B k) : flip (flip x) = x := by funext i; simp [flip]
@[simp] theorem flip_zeros {k} : flip (zeros k) = ones k := rfl
@[simp] theorem flip_ones {k} : flip (ones k) = zeros k := rfl
theorem flip_injective {k} : Function.Injective (@flip k) := fun x y h => by simpa using congrArg flip h

def regs {k : ℕ} (R : Register k) (c : Bool) (x : B k) : B k :=
  if c then flip (R.next (flip x)) else R.next x

theorem regs_shift {k} (R : Register k) (c) (x) : Shift x (regs R c x) := by
  cases c with
  | false => exact R.shift x
  | true =>
    intro i j hij
    have hh := congrArg Bool.not (R.shift (flip x) i j hij)
    simpa [regs,flip] using hh

theorem regs_diff {k} (R : Register k) (x : B k) : regs R false x ≠ regs R true x := by
  intro hh
  exact R.anti x (by simpa [regs] using (congrArg flip hh).symm)

theorem build_walk {k : ℕ} (hk : 2 ≤ k) (R : Register k) (ell : ℕ)
    (hl : 2^k ≤ ell) (hu : ell ≤ 2^(k+1)) :
    ∃ (L : List (B k × Bool)) (y : B k),
      Walk (regs R) (zeros k) ((zeros k,false)::L) y ∧
      ((zeros k,false)::L).length = ell ∧ ((zeros k,false)::L).Nodup ∧
      ∀ x, x ∈ (((zeros k,false)::L).map Prod.fst) ∨ x=y := by
  classical
  let z := zeros k
  let o := ones k
  let f := regs R
  let q := f true z
  let s := 2^k-1
  have hcard : Fintype.card (B k) = 2^k := by simp [B]
  have hpow : 1 < 2^k := one_lt_pow₀ (by decide) (by omega)
  have hs : 0<s := by dsimp [s]; omega
  have hend : 2^k=s+1 := by dsimp [s]; omega
  rw [pow_succ,hend] at hu
  rw [hend] at hl
  have hzo : z ≠ o := by
    intro hh
    have he := congrFun hh (⟨0, by omega⟩ : Fin k)
    exact Bool.false_ne_true he
  have fz : f false z = z := R.zero
  have go : f true o = o := by simp [f,regs,o,R.zero]
  have gi : Function.Injective (f true) := flip_injective.comp (R.next.injective.comp flip_injective)
  have hqz : q ≠ z := fun he => regs_diff R z (fz.trans he.symm)
  have hqo : q ≠ o := fun he => hzo (gi (he.trans go.symm))
  have hreg := circuit_exists (f false) R.next.injective hqz fz R.orbit
  rw [hcard] at hreg
  let F : Circuit (f false) z q s := Classical.choice hreg
  have hrg : ∀ x y : B k, x ≠ o → y ≠ o → ∃ i : ℕ, (f true)^[i] x = y := by
    intro x y hx hy
    obtain ⟨i,hi⟩ := R.orbit (flip x) (flip y)
      (fun h => hx (by simpa [o] using congrArg flip h))
      (fun h => hy (by simpa [o] using congrArg flip h))
    have hflip : Function.Semiconj flip R.next (f true) := by intro v; simp [f,regs]
    have hh := hflip.iterate_right i (flip x)
    rw [hi,flip_flip,flip_flip] at hh
    exact ⟨i,hh.symm⟩
  have hrG := circuit_exists (f true) gi hzo go hrg
  rw [hcard] at hrG
  let G : Circuit (f true) o z s := Classical.choice hrG
  have Gq : G.v 1 = q := by simpa [G.start] using G.step 0
  let A := seg F.v false 0 s
  have hA : Walk f q A q := by simpa [A,F.start,F.close] using walk_seg F.step 0 s
  have aN : A.Nodup := seg_nodup (fun i j _ hi _ hj => F.inj (by omega) (by omega))
  have aZ : ∀ t, (z,t) ∉ A := by
    intro t hm
    obtain ⟨i,_,_,eq⟩ := mem_seg.mp hm
    exact F.avoid i (congrArg Prod.fst eq)
  have aTrue : ∀ x, (x,true) ∉ A := by intro x hm; obtain ⟨i,_,_,eq⟩ := mem_seg.mp hm; simp at eq
  have aCover (x : B k) (hx : x ≠ z) : x ∈ A.map Prod.fst := by
    obtain ⟨i,hi,he⟩ := F.cover x hx
    exact List.mem_map.mpr ⟨(x,false),mem_seg.mpr ⟨i,by omega,by omega,by rw [he]⟩,rfl⟩
  have starts {U b} (h : Walk f q U b) : Walk f z ((z,false)::(z,true)::U) b := by
    apply Walk.cons false
    rw [fz]
    exact Walk.cons true h
  by_cases hlow : ell=s+1
  · let U := seg F.v false 0 (s-1)
    have hU : Walk f q U (F.v (s-1)) := by simpa [U,F.start] using walk_seg F.step 0 (s-1)
    have huSub : ∀ a ∈ U, a ∈ A := by
      intro a h
      obtain ⟨i,hh,hj,hee⟩ := mem_seg.mp h
      exact mem_seg.mpr ⟨i,hh,by omega,hee⟩
    refine ⟨(z,true)::U, F.v (s-1), starts hU, ?_, ?_, ?_⟩
    · simp [U,length_seg]; omega
    · have uu : U.Nodup := seg_nodup (fun i j _ hi _ hj => F.inj (by omega) (by omega))
      change ((z,false)::(z,true)::U).Nodup
      have uz (t : Bool) : (z,t) ∉ U := fun hu => aZ t (huSub _ hu)
      simp [uu,uz]
    · intro x
      by_cases hx : x=z
      · simp [hx]
      obtain ⟨i,hi,he⟩ := F.cover x hx
      by_cases hh : i=s-1
      · exact Or.inr (by rw [← hh,he])
      · apply Or.inl
        simp only [List.map_cons, List.mem_cons]
        right; right
        exact List.mem_map.mpr ⟨(x,false),mem_seg.mpr ⟨i,by omega,by omega,by rw [he]⟩,rfl⟩
  let extra := ell=(s+1)*2
  let r := if extra then s-1 else ell-(s+2)
  have hr : 1+r ≤ s := by dsimp [r,extra]; split <;> omega
  let D := seg G.v true 1 r
  have hD : Walk f q D (G.v (1+r)) := by simpa [D,Gq] using walk_seg G.step 1 r
  have dN : D.Nodup := seg_nodup (fun i j _ hi _ hj => G.inj (by omega) (by omega))
  have dZ : ∀ t, (z,t) ∉ D := by
    intro t hm
    obtain ⟨i,hi,hj,eq⟩ := mem_seg.mp hm
    have hi0 := G.inj (i:=i) (j:=0) (by omega) (by omega) ((congrArg Prod.fst eq).trans G.start.symm)
    omega
  have dO : (o,true) ∉ D := by
    intro hm
    obtain ⟨i,_,_,eq⟩ := mem_seg.mp hm
    exact G.avoid _ (congrArg Prod.fst eq)
  have disj : A.Disjoint D := by
    intro ⟨x,t⟩ ha hd
    obtain ⟨i,_,_,eq⟩ := mem_seg.mp hd
    cases t <;> simp_all
  obtain ⟨M,hM,hP⟩ : ∃ M, Walk f q M q ∧ M.Perm (if extra then (o,true)::A else A) := by
    by_cases he : extra
    · simpa [he] using hA.insert_loop (aCover o hzo.symm) true go
    · exact ⟨_,hA,by simp [he]⟩
  refine ⟨(z,true)::(M++D), _, starts (hM.append hD), ?_, ?_, ?_⟩
  · have hlen := hP.length_eq
    by_cases he : extra <;> simp [r,he,A,D,length_seg] at hlen ⊢ <;> dsimp [extra] at he <;> omega
  · have hperm := (hP.append_right D).cons (z,true) |>.cons (z,false)
    apply hperm.nodup_iff.mpr
    have dFalse (x : B k) : (x,false) ∉ D := by
      intro hh
      obtain ⟨i,_,_,eq⟩ := mem_seg.mp hh
      simp at eq
    by_cases he : extra <;> simp [he,List.nodup_append,aN,dN,aZ,dZ,hzo,aTrue,dO,dFalse]
  · intro x
    by_cases hx : x=z
    · simp [hx]
    apply Or.inl
    simp only [List.map_cons,List.map_append,List.mem_cons,List.mem_append]
    right;right;left
    apply (hP.map Prod.fst).mem_iff.mpr
    by_cases he : extra <;> simp [he,aCover x hx]
end A134

namespace A134

open IntermediateField in
private theorem primitiveBasisExists (E : Type*) [Field E] [Algebra (ZMod 2) E]
    [Finite E] [FiniteDimensional (ZMod 2) E] :
    ∃ g : Eˣ, (∀ x : Eˣ, x ∈ Subgroup.zpowers g) ∧
      ∃ pb : PowerBasis (ZMod 2) E, pb.gen = (g : E) := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have he : (ZMod 2)⟮(g : E)⟯ = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · subst x
      exact zero_mem _
    obtain ⟨i,hi⟩ := Set.mem_range.mp (hg (Units.mk0 x hx))
    have hex : (g : E)^i=x := by
      simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using
        congrArg (fun v : Eˣ => (v : E)) hi
    rw [←hex]
    exact zpow_mem (mem_adjoin_simple_self _ _) _
  let pb := adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ZMod 2) (g : E))
  refine ⟨g,hg,pb.map ((IntermediateField.equivOfEq he).trans IntermediateField.topEquiv),?_⟩
  rfl

theorem primitiveRegisterGenerator (k : ℕ) (hk : 2 ≤ k) :
    ∃ (g : (GaloisField 2 k)ˣ) (pb : PowerBasis (ZMod 2) (GaloisField 2 k)),
      pb.dim=k ∧ pb.gen=(g : GaloisField 2 k) ∧ (g : GaloisField 2 k) ≠ 1 ∧
      ∀ x : (GaloisField 2 k)ˣ, x ∈ Subgroup.zpowers g := by
  classical
  let E:=GaloisField 2 k
  obtain ⟨g,hg,pb,hpb⟩:=primitiveBasisExists E
  have hr := GaloisField.finrank 2 (n:=k) (by omega)
  have hd : pb.dim=k := pb.finrank.symm.trans hr
  refine ⟨g,pb,hd,hpb,?_,hg⟩
  intro he
  have hone : g=1 := Units.ext he
  have ho:=orderOf_eq_card_of_forall_mem_zpowers hg
  rw [hone,orderOf_one] at ho
  rw [Nat.card_units] at ho
  have hce : Nat.card E = 2^k := GaloisField.card 2 k (by omega)
  have hh : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  omega

def asBit (v : ZMod 2) : Bool := decide (v=1)

private theorem bit_inj : Function.Injective asBit := by
  unfold Function.Injective
  decide +kernel

private theorem bit_add : ∀ x y : ZMod 2, asBit y=true → asBit (x+y) = !(asBit x) := by decide +kernel

open Module in
theorem observation {E : Type*} [Field E] [Algebra (ZMod 2) E] [Finite E]
    [FiniteDimensional (ZMod 2) E] (pb : PowerBasis (ZMod 2) E) (hp : 0<pb.dim) :
    ∃ e : E ≃ B pb.dim,
      (e 0 = fun _ => false) ∧
      (∀ x, Shift (e x) (e (pb.gen*x))) ∧
      ∃ v : E, v≠0 ∧ ∀ x : E, e (x+v)=flip (e x) := by
  classical
  let := Fintype.ofFinite E
  let i₀ : Fin pb.dim := ⟨0,hp⟩
  let ℓ:=pb.basis.coord i₀
  have hone : ℓ (pb.basis i₀)=1 := by
    simp only [ℓ, Basis.coord_apply, Basis.repr_self_apply]
    simp
  let obs (x : E) : B pb.dim := fun i => asBit (ℓ (x*pb.basis i))
  have hinj : Function.Injective obs := by
    intro x y hxy
    have he : ℓ.comp (LinearMap.mulLeft (ZMod 2) x) = ℓ.comp (LinearMap.mulLeft (ZMod 2) y) := by
      apply pb.basis.ext
      intro i
      exact bit_inj (congrFun hxy i)
    by_contra hne
    let w:=(x-y)⁻¹*pb.basis i₀
    have hw:=LinearMap.congr_fun he w
    change ℓ (x*w)=ℓ (y*w) at hw
    have hh : ℓ ((x-y)*w)=0 := by rw [sub_mul,map_sub,hw,sub_self]
    have hz := sub_ne_zero.mpr hne
    simp only [w,←mul_assoc,mul_inv_cancel₀ hz,one_mul,hone] at hh
    exact one_ne_zero hh
  have hc : Fintype.card E=Fintype.card (B pb.dim) := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),pb.finrank,ZMod.card]
    simp [B]
  let e := Equiv.ofBijective obs ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hc⟩)
  have e0 : e 0 = fun _ => false := by
    funext i
    change asBit (ℓ (0*pb.basis i))=false
    simp [asBit]
  refine ⟨e,e0,?_,?_⟩
  · intro x i j hij
    change asBit (ℓ (x*pb.basis j))=asBit (ℓ ((pb.gen*x)*pb.basis i))
    apply congrArg (fun z : E => asBit (ℓ z))
    rw [pb.basis_eq_pow,pb.basis_eq_pow,←hij,pow_succ]
    ring
  · let v:=e.symm (fun _=>true)
    have ev : e v = fun _=>true := e.apply_symm_apply _
    have hv : v≠0 := by
      intro h
      rw [h,e0] at ev
      have hbad:=congrFun ev i₀
      contradiction
    refine ⟨v,hv,?_⟩
    intro x
    funext i
    change asBit (ℓ ((x+v)*pb.basis i)) = !(asBit (ℓ (x*pb.basis i)))
    rw [add_mul,map_add]
    exact bit_add _ _ (congrFun ev i)

private theorem from_observation {k : ℕ} {E : Type*} [Field E] [Finite E] (g : Eˣ)
    (gne : (g:E)≠1) (hpow : ∀ h : Eˣ, h ∈ Subgroup.zpowers g)
    (e : E ≃ B k) (e0 : e 0 = fun _ => false)
    (hs : ∀ x, Shift (e x) (e ((g:E)*x)))
    (v : E) (hv : v≠0) (hflip : ∀ x, e (x+v)=flip (e x)) :
    Nonempty (Register k) := by
  classical
  let nx:=e.symm.trans (g.mulLeft.trans e)
  have hn (x : E) : nx (e x)=e ((g:E)*x) := by simp [nx]
  refine ⟨⟨nx,?_,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨z,rfl⟩:=e.surjective x
    rw [hn]
    exact hs z
  · rw [←e0,hn,mul_zero]
  · intro x y hx hy
    obtain ⟨z,rfl⟩:=e.surjective x
    obtain ⟨w,rfl⟩:=e.surjective y
    have hz : z≠0 := fun h => hx (h ▸ e0)
    have hw : w≠0 := fun h => hy (h ▸ e0)
    obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr (hpow (Units.mk0 (w/z) (div_ne_zero hw hz)))
    have hm : (g:E)^i = w/z := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
        congrArg (fun u : Eˣ => (u:E)) hi
    have hit (j : ℕ) : nx^[j] (e z) = e ((g:E)^j*z) := by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply',ih,hn,pow_succ']; simp [mul_assoc]
    exact ⟨i,by rw [hit,hm,div_mul_cancel₀ _ hz]⟩
  · intro x h
    obtain ⟨z,rfl⟩:=e.surjective x
    rw [←hflip,hn,hn,←hflip] at h
    have he:=e.injective h
    rw [mul_add] at he
    have hs : (g:E)*v=v := add_left_cancel he
    exact gne ((mul_left_inj' hv).mp (hs.trans (one_mul v).symm))

theorem existsFeedbackRegister (k : ℕ) (hk : 2 ≤ k) : Nonempty (Register k) := by
  obtain ⟨g,pb,hd,hgen,hne,hpow⟩:=primitiveRegisterGenerator k hk
  obtain ⟨e,e0,hs,v,hv,hf⟩:=observation pb (by omega)
  have hr : Nonempty (Register pb.dim) := by
    apply from_observation g hne hpow e e0 _ v hv hf
    simpa only [hgen] using hs
  simpa only [hd] using hr


end A134

namespace A134

open WordWalk

private def trailOut {s : ℕ} (L : List (B (s+1) × Bool)) (y : B (s+1)) : List Bool :=
  (L.map (fun e => e.1 0)) ++ List.ofFn y

private def edgeText {s : ℕ} (f : Bool → B (s+1) → B (s+1)) (e : B (s+1) × Bool) :=
  e.1 0 :: List.ofFn (f e.2 e.1)

private theorem shift_take {s : ℕ} {x y : B (s+1)} (h : Shift x y) :
    (List.ofFn y).take s = List.ofFn (fun i : Fin s => x i.succ) := by
  calc
    _ = List.ofFn (fun i : Fin s => y i.castSucc) := by
      rw [List.ofFn_succ_last (f:=y)]
      exact List.take_left' (by simp)
    _ = _ := congrArg List.ofFn (funext fun i => (h i.castSucc i.succ rfl).symm)

private theorem edge_head {s : ℕ} (f : Bool → B (s+1) → B (s+1))
    (hs : ∀ t x, Shift x (f t x)) (e : B (s+1) × Bool) :
    (edgeText f e).take (s+1) = List.ofFn e.1 := by
  rw [edgeText, List.take_succ_cons, shift_take (hs _ _), ←List.ofFn_succ]

private theorem trail_head {s : ℕ} {f : Bool → B (s+1) → B (s+1)} (hs : ∀ t x, Shift x (f t x))
    {x y L} (h : Walk f x L y) : (trailOut L y).take (s+1) = List.ofFn x := by
  induction h with
  | nil => simp [trailOut]
  | @cons a b L t rest ih =>
    change a 0 :: (trailOut L b).take s = List.ofFn a
    have e := congrArg (List.take s) ih
    simp only [List.take_take, Nat.min_eq_left (Nat.le_succ s)] at e
    rw [e,shift_take (hs t a), ←List.ofFn_succ]

private theorem trail_windows {s : ℕ} {f : Bool → B (s+1) → B (s+1)} (hs : ∀ t x, Shift x (f t x))
    {x y L} (h : Walk f x L y) :
    ((List.range L.length).map (fun i => ((trailOut L y).drop i).take (s+2))) =
      L.map (edgeText f) := by
  induction h with
  | nil => rfl
  | @cons a b L t rest ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_cons,List.map_map]
    change (a 0 :: (trailOut L b).take (s+1)) :: _ = _
    rw [trail_head hs rest]
    exact congrArg (List.cons _) ih

private theorem trail_cover {s : ℕ} {f : Bool → B (s+1) → B (s+1)} (hs : ∀ t x, Shift x (f t x))
    {x y L} (h : Walk f x L y) {v} (hv : v ∈ L.map Prod.fst ∨ v=y) :
    List.ofFn v <:+: trailOut L y := by
  induction h with
  | nil a =>
    have eq : v=a := by simpa using hv
    simp [eq,trailOut]
  | @cons a b L t rest ih =>
    simp only [List.map_cons,List.mem_cons] at hv
    rcases hv with (he|hv)|hv
    · rw [he,←trail_head hs (Walk.cons t rest)]
      exact (List.take_prefix ..).isInfix
    · exact (ih (Or.inl hv)).trans (List.suffix_cons _ _).isInfix
    · exact (ih (Or.inr hv)).trans (List.suffix_cons _ _).isInfix

private theorem edge_injective {s : ℕ} (f : Bool → B (s+1) → B (s+1)) (hs : ∀ t x, Shift x (f t x))
    (hd : ∀ x, f false x ≠ f true x) : Function.Injective (edgeText f) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ eq
  have eh := congrArg (List.take (s+1)) eq
  rw [edge_head f hs,edge_head f hs] at eh
  obtain rfl := List.ofFn_injective eh
  have et := List.ofFn_injective (List.cons.inj eq).2
  cases t <;> cases u <;> first | rfl | exact False.elim (hd a et) | exact False.elim (hd a et.symm)

private theorem word_of_length {d : ℕ} (u : List Bool) (hu : u.length=d) :
    ∃ f : B d, List.ofFn f=u := hu ▸ ⟨u.get,List.ofFn_get u⟩

theorem trail_word {k : ℕ} (hk : 0<k) (f : Bool → B k → B k)
    (hs : ∀ t x, Shift x (f t x)) (hd : ∀ x, f false x ≠ f true x)
    (hz : f false (fun _=>false) = (fun _=>false)) (L : List (B k × Bool)) (y : B k)
    (hw : Walk f (fun _=>false) (((fun _=>false),false)::L) y)
    (hn : (((fun _=>false),false)::L).Nodup)
    (hc : ∀ x, x ∈ ((((fun _=>false),false)::L).map Prod.fst) ∨ x=y) :
    ∃ w : List Bool, w.length = (((fun _ : Fin k=>false),false)::L).length+k ∧
      List.replicate (k+1) false <+: w ∧ Nice w k := by
  cases k with
  | zero => omega
  | succ s =>
    let z : B (s+1) := fun _ => false
    let P := (z,false)::L
    let w := trailOut P y
    have hl : w.length=P.length+(s+1) := by simp [w,trailOut]
    refine ⟨w,hl,?_,?_,?_⟩
    · have hh : Walk f (f false z) L y := by cases hw; assumption
      have ht : (trailOut L y).take (s+1) = List.replicate (s+1) false := by
        rw [trail_head hs hh, show f false z=z from hz,List.ofFn_const]
      have hp : List.replicate (s+1) false <+: trailOut L y := ht ▸ List.take_prefix _ _
      obtain ⟨v,hv⟩ := hp
      exact ⟨v,by exact congrArg (List.cons false) hv⟩
    · intro u hu
      obtain ⟨z',rfl⟩ := word_of_length u hu
      exact trail_cover hs hw (hc z')
    · rw [hl,Nat.add_sub_cancel_right,trail_windows hs hw]
      exact hn.map (edge_injective f hs hd)

end A134

namespace A134

theorem rich_prefix {k n : ℕ} (hk : 1 ≤ k) (lo : 2^k+k ≤ n) (hi : n ≤ 2^(k+1)+k) :
    ∃ w : List Bool, w.length=n ∧ List.replicate (k+1) false <+: w ∧ Nice w k := by
  by_cases h : k=1
  · subst k
    exact rich_one (by norm_num at lo; omega) (by norm_num at hi; omega)
  let R : Register k := Classical.choice (existsFeedbackRegister k (by omega))
  obtain ⟨L,y,hW,hlen,hN,hC⟩ := build_walk (by omega) R (n-k) (by omega) (by omega)
  obtain ⟨w,hw,hpref,hnice⟩ := trail_word (by omega) (regs R) (regs_shift R) (regs_diff R) R.zero L y hW hN hC
  exact ⟨w,by rw [hw,hlen]; omega,hpref,hnice⟩


end A134

theorem OMA.solution : type_of% @OMA.S_oeis_a134466.main := by
  apply A134.solve_core
  · exact fun hk lo hi => A134.rich_prefix hk lo hi
  · exact fun hk len h hp => A134.nice_prepend_boundary hk len h hp
  · exact fun h hp => A134.nice_drop_zero h hp
  · exact fun h => A134.nice_not_long_zeros h
