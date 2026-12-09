import OMAReductions.R_arxiv_1809_04421_R1

/-!
# Proof of step `arxiv-1809.04421.R1.H1`

Claim: for every `c` satisfying the decreasing-tree recurrence, `fertility π = c n (word π)`.

* `stackSort_max`: if `m` exceeds every entry of `L`, `R` and the stack `st`, then
  `stackSort (L ++ m :: R) st = stackSort L st ++ stackSort R [] ++ [m]` (Defant's decomposition
  `s(L m R) = s(L) s(R) m`, with the stack carried along). `stackSort_perm` shows the output is a
  rearrangement of the input together with the stack.
* `S w` is the finset of rearrangements `u` of `w` with `stackSort u [] = w`.
  `stackSort_last_max` shows the last output letter of a duplicate-free word is its maximum, so
  `S (v ++ [m])` is empty unless every entry of `v` is below `m`; in that case `S_eq_T` splits each
  preimage at `m`, and `card_T` counts the pieces: `#S (v ++ [m]) = sum over i of
  #S (v.take i) * #S (v.drop i)`.
* `card_S_eq`: by induction on the fuel, `#S w = c fuel w` for duplicate-free `w` with
  `w.length <= fuel`.
* `fertility_eq_card`: `σ ↦ word σ` is a bijection from the permutations counted by `fertility π`
  onto `S (word π)`.
-/
open OMA.S_arxiv_1809_04421

namespace OMA.Q13Defant

theorem popUntil_nil (x : ℕ) : popUntil x [] = ([], []) := rfl

theorem popUntil_cons (x t : ℕ) (st : List ℕ) :
    popUntil x (t :: st) =
      if x < t then ([], t :: st) else (t :: (popUntil x st).1, (popUntil x st).2) := rfl

theorem stackSort_nil (st : List ℕ) : stackSort [] st = st := rfl

theorem stackSort_cons (x : ℕ) (xs st : List ℕ) :
    stackSort (x :: xs) st = (popUntil x st).1 ++ stackSort xs (x :: (popUntil x st).2) := rfl

theorem popUntil_append (x : ℕ) : ∀ st : List ℕ, (popUntil x st).1 ++ (popUntil x st).2 = st
  | [] => rfl
  | t :: st => by
    rw [popUntil_cons]
    split_ifs with h
    · rfl
    · simp only [List.cons_append, popUntil_append x st]

theorem mem_of_mem_popUntil_snd {x y : ℕ} {st : List ℕ} (h : y ∈ (popUntil x st).2) :
    y ∈ st := by
  rw [← popUntil_append x st]
  exact List.mem_append_right _ h

theorem popUntil_snoc (x m : ℕ) (hx : x < m) :
    ∀ st : List ℕ, popUntil x (st ++ [m]) = ((popUntil x st).1, (popUntil x st).2 ++ [m])
  | [] => by
    rw [List.nil_append, popUntil_cons, if_pos hx, popUntil_nil]
    rfl
  | t :: st => by
    rw [List.cons_append, popUntil_cons, popUntil_cons, popUntil_snoc x m hx st]
    split_ifs with h
    · rfl
    · rfl

theorem popUntil_all (m : ℕ) : ∀ st : List ℕ, (∀ t ∈ st, t < m) → popUntil m st = (st, [])
  | [], _ => rfl
  | t :: st, h => by
    have ht : ¬ m < t := Nat.not_lt.mpr (Nat.le_of_lt (h t (by simp)))
    rw [popUntil_cons, if_neg ht, popUntil_all m st (fun y hy => h y (by simp [hy]))]

theorem stackSort_snoc (m : ℕ) : ∀ (R st : List ℕ), (∀ x ∈ R, x < m) →
    stackSort R (st ++ [m]) = stackSort R st ++ [m]
  | [], st, _ => rfl
  | x :: xs, st, h => by
    have hx : x < m := h x (by simp)
    have ih := stackSort_snoc m xs (x :: (popUntil x st).2) (fun y hy => h y (by simp [hy]))
    rw [stackSort_cons, stackSort_cons, popUntil_snoc x m hx st]
    dsimp only
    rw [List.cons_append] at ih
    rw [ih, List.append_assoc]

theorem stackSort_max (m : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, x < m) :
    ∀ (L st : List ℕ), (∀ x ∈ L, x < m) → (∀ x ∈ st, x < m) →
      stackSort (L ++ m :: R) st = stackSort L st ++ stackSort R [] ++ [m]
  | [], st, _, hst => by
    have h1 := stackSort_snoc m R [] hR
    rw [List.nil_append] at h1
    rw [List.nil_append, stackSort_cons, popUntil_all m st hst, stackSort_nil]
    dsimp only
    rw [h1, List.append_assoc]
  | x :: xs, st, hL, hst => by
    have ih := stackSort_max m R hR xs (x :: (popUntil x st).2)
      (fun y hy => hL y (by simp [hy]))
      (fun y hy => by
        rcases List.mem_cons.mp hy with h | h
        · rw [h]; exact hL x (by simp)
        · exact hst y (mem_of_mem_popUntil_snd h))
    rw [List.cons_append, stackSort_cons, stackSort_cons, ih]
    simp only [List.append_assoc]

theorem stackSort_perm : ∀ (w st : List ℕ), List.Perm (stackSort w st) (w ++ st)
  | [], st => by rw [stackSort_nil, List.nil_append]
  | x :: xs, st => by
    rw [stackSort_cons]
    have hst := popUntil_append x st
    have ih := stackSort_perm xs (x :: (popUntil x st).2)
    generalize (popUntil x st).1 = a at hst ih ⊢
    generalize (popUntil x st).2 = b at hst ih ⊢
    subst hst
    refine (ih.append_left a).trans ?_
    rw [List.perm_iff_count]
    intro y
    simp only [List.count_append, List.count_cons, List.cons_append]
    omega

theorem perm_of_stackSort {u w : List ℕ} (h : stackSort u [] = w) : List.Perm u w := by
  have h1 := stackSort_perm u []
  rw [h, List.append_nil] at h1
  exact h1.symm

/-- Preimages of `w` under stack sorting, among rearrangements of `w`. -/
def S (w : List ℕ) : Finset (List ℕ) :=
  w.permutations.toFinset.filter (fun u => stackSort u [] = w)

theorem mem_S {u w : List ℕ} : u ∈ S w ↔ stackSort u [] = w := by
  unfold S
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  exact ⟨fun h => h.2, fun h => ⟨perm_of_stackSort h, h⟩⟩

theorem length_of_mem_S {u w : List ℕ} (h : u ∈ S w) : u.length = w.length :=
  (perm_of_stackSort (mem_S.mp h)).length_eq

theorem card_S_nil : (S []).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨[], ?_⟩
  ext u
  rw [mem_S, Finset.mem_singleton]
  constructor
  · intro h
    have h1 := (perm_of_stackSort h).length_eq
    exact List.length_eq_zero_iff.mp (by simpa using h1)
  · rintro rfl
    rfl

theorem not_mem_of_nodup_snoc {v : List ℕ} {m : ℕ} (h : (v ++ [m]).Nodup) : m ∉ v := by
  have h1 := (List.nodup_cons.mp (List.nodup_middle.mp h)).1
  simpa using h1

theorem stackSort_last_max {u v : List ℕ} {m : ℕ} (hu : u.Nodup)
    (h : stackSort u [] = v ++ [m]) : ∀ x ∈ v, x < m := by
  have hperm := perm_of_stackSort h
  have hne : u.toFinset.Nonempty := by
    refine ⟨m, ?_⟩
    rw [List.mem_toFinset]
    exact hperm.mem_iff.mpr (by simp)
  obtain ⟨M, hMu, hMmax⟩ := Finset.exists_max_image u.toFinset (fun x => x) hne
  rw [List.mem_toFinset] at hMu
  have hvnd : (v ++ [m]).Nodup := hperm.nodup_iff.mp hu
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hMu
  have hnd := List.nodup_middle.mp hu
  have hML : M ∉ L ++ R := (List.nodup_cons.mp hnd).1
  have hlt : ∀ y ∈ L ++ R, y < M := by
    intro y hy
    have hle : y ≤ M := hMmax y (List.mem_toFinset.mpr (by
      rcases List.mem_append.mp hy with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)))
    have hne : y ≠ M := fun e => hML (e ▸ hy)
    omega
  rw [stackSort_max M R (fun y hy => hlt y (List.mem_append_right _ hy)) L []
    (fun y hy => hlt y (List.mem_append_left _ hy)) (by simp)] at h
  have hMm : M = m := by
    have h2 := List.append_inj_right' h rfl
    simpa using h2
  subst hMm
  intro x hx
  have hxu : x ∈ L ++ M :: R := hperm.mem_iff.mpr (List.mem_append_left _ hx)
  have hxM : x ≠ M := fun e => not_mem_of_nodup_snoc hvnd (e ▸ hx)
  rcases List.mem_append.mp hxu with h1 | h1
  · exact hlt x (List.mem_append_left _ h1)
  · rcases List.mem_cons.mp h1 with h2 | h2
    · exact absurd h2 hxM
    · exact hlt x (List.mem_append_right _ h2)

/-- Split preimages at the maximum. -/
def T (v : List ℕ) (m : ℕ) : Finset (List ℕ) :=
  (Finset.range (v.length + 1)).biUnion
    (fun i => (S (v.take i) ×ˢ S (v.drop i)).image (fun p => p.1 ++ m :: p.2))

theorem S_eq_T (v : List ℕ) (m : ℕ) (hv : ∀ x ∈ v, x < m) : S (v ++ [m]) = T v m := by
  ext u
  rw [mem_S, T, Finset.mem_biUnion]
  constructor
  · intro h
    have hperm := perm_of_stackSort h
    have hmu : m ∈ u := hperm.mem_iff.mpr (by simp)
    obtain ⟨L, R, rfl⟩ := List.append_of_mem hmu
    have hLR : List.Perm (L ++ R) v := by
      have h1 : List.Perm (m :: (L ++ R)) (m :: v) :=
        List.perm_middle.symm.trans (hperm.trans (List.perm_append_singleton m v))
      exact h1.cons_inv
    have hLv : ∀ y ∈ L, y < m := fun y hy => hv y (hLR.mem_iff.mp (List.mem_append_left _ hy))
    have hRv : ∀ y ∈ R, y < m := fun y hy => hv y (hLR.mem_iff.mp (List.mem_append_right _ hy))
    rw [stackSort_max m R hRv L [] hLv (by simp)] at h
    have h2 : stackSort L [] ++ stackSort R [] = v := List.append_cancel_right h
    have hlenL : (stackSort L []).length = L.length := (perm_of_stackSort rfl).length_eq.symm
    refine ⟨L.length, ?_, ?_⟩
    · rw [Finset.mem_range]
      have h3 := congrArg List.length h2
      rw [List.length_append] at h3
      omega
    · rw [Finset.mem_image]
      refine ⟨(L, R), ?_, rfl⟩
      rw [Finset.mem_product, mem_S, mem_S]
      constructor
      · rw [← h2, List.take_left' hlenL]
      · rw [← h2, List.drop_left' hlenL]
  · rintro ⟨i, _, hu⟩
    rw [Finset.mem_image] at hu
    obtain ⟨⟨L, R⟩, hLR, rfl⟩ := hu
    rw [Finset.mem_product, mem_S, mem_S] at hLR
    obtain ⟨hL, hR⟩ := hLR
    dsimp only at hL hR ⊢
    have hLv : ∀ y ∈ L, y < m :=
      fun y hy => hv y (List.mem_of_mem_take ((perm_of_stackSort hL).mem_iff.mp hy))
    have hRv : ∀ y ∈ R, y < m :=
      fun y hy => hv y (List.mem_of_mem_drop ((perm_of_stackSort hR).mem_iff.mp hy))
    rw [stackSort_max m R hRv L [] hLv (by simp), hL, hR, List.take_append_drop]

theorem append_cons_eq_left (m : ℕ) : ∀ (L L' R R' : List ℕ), m ∉ L → m ∉ L' →
    L ++ m :: R = L' ++ m :: R' → L = L'
  | [], [], _, _, _, _, _ => rfl
  | [], b :: L', R, R', _, h', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [h.1]; simp) h'
  | a :: L, [], R, R', h, _, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact absurd (by rw [← heq.1]; simp) h
  | a :: L, b :: L', R, R', h, h', heq => by
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    rw [append_cons_eq_left m L L' R R' (fun hm => h (List.mem_cons_of_mem _ hm))
      (fun hm => h' (List.mem_cons_of_mem _ hm)) heq]

theorem card_T (v : List ℕ) (m : ℕ) (hm : m ∉ v) :
    (T v m).card =
      ∑ i ∈ Finset.range (v.length + 1), (S (v.take i)).card * (S (v.drop i)).card := by
  rw [T, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨L, R⟩ hLR ⟨L', R'⟩ hLR' heq
    rw [Finset.coe_product, Set.mem_prod] at hLR hLR'
    dsimp only at heq hLR hLR'
    have h1 := length_of_mem_S (Finset.mem_coe.mp hLR.1)
    have h2 := length_of_mem_S (Finset.mem_coe.mp hLR'.1)
    obtain ⟨rfl, h3⟩ := List.append_inj heq (h1.trans h2.symm)
    rw [List.cons.injEq] at h3
    rw [h3.2]
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro u hui huj
    rw [Finset.mem_image] at hui huj
    obtain ⟨⟨L, R⟩, hLR, rfl⟩ := hui
    obtain ⟨⟨L', R'⟩, hLR', heq⟩ := huj
    rw [Finset.mem_product] at hLR hLR'
    dsimp only at hLR hLR' heq
    have hmL : m ∉ L := fun h =>
      hm (List.mem_of_mem_take ((perm_of_stackSort (mem_S.mp hLR.1)).mem_iff.mp h))
    have hmL' : m ∉ L' := fun h =>
      hm (List.mem_of_mem_take ((perm_of_stackSort (mem_S.mp hLR'.1)).mem_iff.mp h))
    have hLL := append_cons_eq_left m L' L R' R hmL' hmL heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hi' : L.length = i := by
      rw [length_of_mem_S hLR.1, List.length_take]
      omega
    have hj' : L'.length = j := by
      rw [length_of_mem_S hLR'.1, List.length_take]
      omega
    exact hij (hi'.symm.trans (hLL ▸ hj'))

theorem card_S_eq (c : ℕ → List ℕ → ℕ) (h0 : ∀ fuel, c fuel [] = 1)
    (h1 : ∀ fuel v m, c (fuel + 1) (v ++ [m]) = if v.all (fun x ↦ decide (x < m)) then
      ∑ i ∈ Finset.range (v.length + 1), c fuel (v.take i) * c fuel (v.drop i) else 0) :
    ∀ (fuel : ℕ) (w : List ℕ), w.Nodup → w.length ≤ fuel → (S w).card = c fuel w := by
  intro fuel
  induction fuel with
  | zero =>
    intro w _ hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw0
    rw [card_S_nil, h0]
  | succ fuel ih =>
    intro w hnd hw
    cases w using List.reverseRecOn with
    | nil => rw [card_S_nil, h0]
    | append_singleton v m =>
      rw [h1]
      have hmv : m ∉ v := not_mem_of_nodup_snoc hnd
      have hvnd : v.Nodup := (List.nodup_append.mp hnd).1
      have hvlen : v.length ≤ fuel := by
        rw [List.length_append, List.length_singleton] at hw
        omega
      by_cases hall : ∀ x ∈ v, x < m
      · have hall' : v.all (fun x ↦ decide (x < m)) = true := by simpa using hall
        rw [if_pos hall', S_eq_T v m hall, card_T v m hmv]
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (v.take i) (hvnd.sublist (List.take_sublist _ _))
            ((List.length_take_le' _ _).trans hvlen),
          ih (v.drop i) (hvnd.sublist (List.drop_sublist _ _))
            (by rw [List.length_drop]; omega)]
      · have hall' : ¬ v.all (fun x ↦ decide (x < m)) = true := by simpa using hall
        rw [if_neg hall', Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        exact hall (stackSort_last_max ((perm_of_stackSort (mem_S.mp hu)).nodup_iff.mpr hnd)
          (mem_S.mp hu))

theorem word_injective (n : ℕ) : Function.Injective (word : Equiv.Perm (Fin n) → List ℕ) := by
  intro σ τ h
  have h' := List.ofFn_injective h
  ext i
  exact congrFun h' i

theorem word_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (word π).Nodup := by
  rw [word, List.nodup_ofFn]
  exact Fin.val_injective.comp π.injective

theorem exists_perm_word {n : ℕ} (π : Equiv.Perm (Fin n)) (u : List ℕ)
    (hu : List.Perm u (word π)) : ∃ σ : Equiv.Perm (Fin n), word σ = u := by
  have hlen : u.length = n := by rw [hu.length_eq, word, List.length_ofFn]
  have hnd : u.Nodup := hu.nodup_iff.mpr (word_nodup π)
  have hlt : ∀ x ∈ u, x < n := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (hu.mem_iff.mp hx)
    rw [← hi]
    exact (π i).isLt
  let f : Fin n → Fin n := fun i => ⟨u[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : u[i.val]'(by omega) = u[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((hnd.getElem_inj_iff).mp h1)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  apply List.ext_getElem
  · rw [word, List.length_ofFn, hlen]
  · intro i h1 h2
    simp [word, f]

theorem fertility_eq_card {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fertility π = (S (word π)).card := by
  unfold fertility
  rw [← Finset.card_image_of_injective _ (word_injective n)]
  congr 1
  ext u
  rw [Finset.mem_image, mem_S]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (Finset.mem_filter.mp hσ).2
  · intro h
    obtain ⟨σ, rfl⟩ := exists_perm_word π u (perm_of_stackSort h)
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

end OMA.Q13Defant

theorem OMA.solution : OMA.R_arxiv_1809_04421_R1.H1 := by
  intro c h0 h1 n π
  rw [OMA.Q13Defant.fertility_eq_card]
  exact OMA.Q13Defant.card_S_eq c h0 h1 n (word π) (OMA.Q13Defant.word_nodup π)
    (by simp [word])
