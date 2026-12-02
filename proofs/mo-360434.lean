import OMAStatements.S_mo_360434

/-!
Proof of the expected subtree size formula for uniform labelled rooted trees via Joyal's bijection.
-/

open scoped BigOperators

namespace MO360434

open OMA.S_mo_360434

section Step1

lemma pathTo_isPath {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    (pathTo T r w).IsPath :=
  (T.property.existsUnique_path r w).exists.choose_spec

lemma pathTo_unique {n : ℕ} (T : LabelledTree n) {r w : Fin n}
    (p : T.val.Walk r w) (hp : p.IsPath) : p = pathTo T r w :=
  (T.property.existsUnique_path r w).unique hp (pathTo_isPath T r w)

lemma sum_subtreeSize {n : ℕ} (T : LabelledTree n) (r : Fin n) :
    ∑ v : Fin n, subtreeSize T r v = ∑ w : Fin n, (pathTo T r w).support.length := by
  classical
  simp only [subtreeSize, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.card_filter]
  have hset : (Finset.univ : Finset (Fin n)).filter (fun x => x ∈ (pathTo T r w).support) =
      (pathTo T r w).support.toFinset := by
    ext x
    simp
  rw [hset, List.toFinset_card_of_nodup (pathTo_isPath T r w).support_nodup]

end Step1

section Step2

def IsPeriodic {n : ℕ} (f : Fin n → Fin n) (x : Fin n) : Prop :=
  ∃ k : ℕ, 0 < k ∧ f^[k] x = x

noncomputable def periodicSet {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (IsPeriodic f)

lemma mem_periodicSet {n : ℕ} {f : Fin n → Fin n} {x : Fin n} :
    x ∈ periodicSet f ↔ IsPeriodic f x := by
  classical
  simp [periodicSet]

lemma eventually_periodic {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    ∃ m : ℕ, IsPeriodic f (f^[m] x) := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m] x)
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨a, b - a, Nat.sub_pos_of_lt h, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact heq.symm
  · refine ⟨b, a - b, Nat.sub_pos_of_lt h, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact heq

lemma periodicSet_nonempty {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    (periodicSet f).Nonempty := by
  let x0 : Fin n := ⟨0, hn⟩
  obtain ⟨m, hm⟩ := eventually_periodic f x0
  exact ⟨f^[m] x0, mem_periodicSet.mpr hm⟩

lemma isPeriodic_map {n : ℕ} {f : Fin n → Fin n} {x : Fin n} (hx : IsPeriodic f x) :
    IsPeriodic f (f x) := by
  obtain ⟨k, hk, hkx⟩ := hx
  refine ⟨k, hk, ?_⟩
  rw [← Function.iterate_succ_apply f k x, Function.iterate_succ_apply' f k x, hkx]

lemma isPeriodic_iterate {n : ℕ} {f : Fin n → Fin n} {x : Fin n} (hx : IsPeriodic f x) :
    ∀ m : ℕ, IsPeriodic f (f^[m] x)
  | 0 => hx
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact isPeriodic_map (isPeriodic_iterate hx m)

lemma iterate_mul_eq_self {n : ℕ} {f : Fin n → Fin n} {x : Fin n} {k : ℕ}
    (hk : f^[k] x = x) : ∀ m : ℕ, f^[m * k] x = x
  | 0 => by simp
  | m + 1 => by
    rw [Nat.add_mul, Nat.one_mul, Function.iterate_add_apply, hk, iterate_mul_eq_self hk m]

lemma injOn_periodicSet {n : ℕ} (f : Fin n → Fin n) :
    Set.InjOn f (periodicSet f : Set (Fin n)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_periodicSet] at hx hy
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have h1 : f^[a * b] x = x := by
    rw [Nat.mul_comm]
    exact iterate_mul_eq_self hax b
  have h2 : f^[a * b] y = y := iterate_mul_eq_self hby a
  rw [← h1, ← h2]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hab.ne'
  rw [hk, Function.iterate_succ_apply, Function.iterate_succ_apply, hxy]

lemma image_periodicSet {n : ℕ} (f : Fin n → Fin n) :
    (periodicSet f).image f = periodicSet f := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact mem_periodicSet.mpr (isPeriodic_map (mem_periodicSet.mp hx))
  · rw [Finset.card_image_of_injOn (injOn_periodicSet f)]

noncomputable def sortedPeriodic {n : ℕ} (f : Fin n → Fin n) : List (Fin n) :=
  (periodicSet f).sort (· ≤ ·)

noncomputable def periodicImageList {n : ℕ} (f : Fin n → Fin n) : List (Fin n) :=
  (sortedPeriodic f).map f

lemma sortedPeriodic_nodup {n : ℕ} (f : Fin n → Fin n) : (sortedPeriodic f).Nodup :=
  (periodicSet f).sort_nodup (· ≤ ·)

lemma sortedPeriodic_toFinset {n : ℕ} (f : Fin n → Fin n) :
    (sortedPeriodic f).toFinset = periodicSet f := by
  ext x
  simp [sortedPeriodic]

lemma periodicImageList_nodup {n : ℕ} (f : Fin n → Fin n) : (periodicImageList f).Nodup :=
  (sortedPeriodic_nodup f).map_on fun x hx y hy hxy =>
    injOn_periodicSet f (by simpa [sortedPeriodic] using hx)
      (by simpa [sortedPeriodic] using hy) hxy

lemma periodicImageList_ne_nil {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    periodicImageList f ≠ [] := by
  obtain ⟨x, hx⟩ := periodicSet_nonempty hn f
  intro h
  have : f x ∈ periodicImageList f :=
    List.mem_map.mpr ⟨x, (Finset.mem_sort (· ≤ ·)).mpr hx, rfl⟩
  rw [h] at this
  exact List.not_mem_nil this

lemma periodicImageList_toFinset {n : ℕ} (f : Fin n → Fin n) :
    (periodicImageList f).toFinset = periodicSet f := by
  rw [← image_periodicSet f]
  ext y
  simp [periodicImageList, sortedPeriodic]

lemma periodicImageList_length {n : ℕ} (f : Fin n → Fin n) :
    (periodicImageList f).length = (periodicSet f).card := by
  rw [periodicImageList, List.length_map, sortedPeriodic, Finset.length_sort]

end Step2

section Step3

noncomputable def joyalToFun {n : ℕ} (T : LabelledTree n) (r w : Fin n) (x : Fin n) : Fin n :=
  let L := (pathTo T r w).support
  let S := L.toFinset
  let S_sorted := S.sort (· ≤ ·)
  if hx : x ∈ S then
    have hidx : S_sorted.idxOf x < L.length := by
      have h1 : S_sorted.idxOf x < S_sorted.length :=
        List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hx)
      have hlen : S_sorted.length = L.length := by
        rw [Finset.length_sort, List.toFinset_card_of_nodup (pathTo_isPath T r w).support_nodup]
      omega
    L[S_sorted.idxOf x]'hidx
  else
    (pathTo T x r).snd

lemma joyalToFun_of_mem {n : ℕ} (T : LabelledTree n) (r w : Fin n) {x : Fin n}
    (hx : x ∈ (pathTo T r w).support) :
    let L := (pathTo T r w).support
    let S_sorted := L.toFinset.sort (· ≤ ·)
    have hidx : S_sorted.idxOf x < L.length := by
      have h1 : S_sorted.idxOf x < S_sorted.length :=
        List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (List.mem_toFinset.mpr hx))
      have hlen : S_sorted.length = L.length := by
        rw [Finset.length_sort, List.toFinset_card_of_nodup (pathTo_isPath T r w).support_nodup]
      omega
    joyalToFun T r w x = L[S_sorted.idxOf x]'hidx := by
  intro L S_sorted hidx
  dsimp only [joyalToFun]
  rw [dif_pos (List.mem_toFinset.mpr hx)]

lemma joyalToFun_of_not_mem {n : ℕ} (T : LabelledTree n) (r w : Fin n) {x : Fin n}
    (hx : x ∉ (pathTo T r w).support) :
    joyalToFun T r w x = (pathTo T x r).snd := by
  dsimp only [joyalToFun]
  rw [dif_neg (by simpa using hx)]

lemma joyalToFun_map_sorted {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    let L := (pathTo T r w).support
    let S_sorted := L.toFinset.sort (· ≤ ·)
    S_sorted.map (joyalToFun T r w) = L := by
  intro L S_sorted
  have hlen : S_sorted.length = L.length := by
    rw [Finset.length_sort, List.toFinset_card_of_nodup (pathTo_isPath T r w).support_nodup]
  refine List.ext_getElem (by simpa using hlen) fun i hi1 hi2 => ?_
  rw [List.getElem_map]
  have hxmem : S_sorted[i] ∈ L :=
    List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
  rw [joyalToFun_of_mem T r w hxmem]
  have hnodup : S_sorted.Nodup := L.toFinset.sort_nodup (· ≤ ·)
  have hidx : S_sorted.idxOf (S_sorted[i]) = i := hnodup.idxOf_getElem i _
  congr 1

lemma joyalToFun_mem_support_of_mem {n : ℕ} (T : LabelledTree n) (r w : Fin n)
    {x : Fin n} (hx : x ∈ (pathTo T r w).support) :
    joyalToFun T r w x ∈ (pathTo T r w).support := by
  rw [joyalToFun_of_mem T r w hx]
  exact List.getElem_mem _

lemma joyalToFun_injOn_support {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    Set.InjOn (joyalToFun T r w) {x | x ∈ (pathTo T r w).support} := by
  intro a ha b hb hab
  let L := (pathTo T r w).support
  let S_sorted := L.toFinset.sort (· ≤ ·)
  have h1 := joyalToFun_of_mem T r w ha
  have h2 := joyalToFun_of_mem T r w hb
  rw [h1, h2] at hab
  have hinj := (pathTo_isPath T r w).support_nodup.getElem_inj_iff.mp hab
  have ha' : S_sorted.idxOf a < S_sorted.length :=
    List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (List.mem_toFinset.mpr ha))
  have hb' : S_sorted.idxOf b < S_sorted.length :=
    List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (List.mem_toFinset.mpr hb))
  have ha_get : S_sorted[S_sorted.idxOf a]'ha' = a := List.getElem_idxOf ha'
  have hb_get : S_sorted[S_sorted.idxOf b]'hb' = b := List.getElem_idxOf hb'
  rw [← ha_get, ← hb_get]
  congr 1

lemma joyalToFun_periodic_of_mem {n : ℕ} (T : LabelledTree n) (r w : Fin n)
    {x : Fin n} (hx : x ∈ (pathTo T r w).support) :
    IsPeriodic (joyalToFun T r w) x := by
  let f := joyalToFun T r w
  have hmem : ∀ m : ℕ, f^[m] x ∈ (pathTo T r w).support := by
    intro m
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact joyalToFun_mem_support_of_mem T r w ih
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m] x)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
  clear hab
  induction a generalizing b with
  | zero =>
    exact ⟨b, hlt, heq.symm⟩
  | succ a ih =>
    have hbpos : 0 < b := lt_trans (Nat.zero_lt_succ a) hlt
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
    have hfa : f^[a] x ∈ (pathTo T r w).support := hmem a
    have hfb : f^[b'] x ∈ (pathTo T r w).support := hmem b'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    have heq' : f^[a] x = f^[b'] x := joyalToFun_injOn_support T r w hfa hfb heq
    exact ih b' heq' (Nat.lt_of_succ_lt_succ hlt)

lemma joyalToFun_not_periodic_of_not_mem {n : ℕ} (T : LabelledTree n) (r w : Fin n)
    {x : Fin n} (hx : x ∉ (pathTo T r w).support) :
    ¬ IsPeriodic (joyalToFun T r w) x := by
  let f := joyalToFun T r w
  have hstep : ∀ y : Fin n, y ∉ (pathTo T r w).support →
      (pathTo T (f y) r).length + 1 = (pathTo T y r).length := by
    intro y hy
    have hyr : y ≠ r := by
      rintro rfl
      exact hy (SimpleGraph.Walk.start_mem_support _)
    have hnotnil : ¬ (pathTo T y r).Nil := SimpleGraph.Walk.not_nil_of_ne hyr
    have htail_isPath : (pathTo T y r).tail.IsPath := (pathTo_isPath T y r).tail
    have hfy : f y = (pathTo T y r).snd := joyalToFun_of_not_mem T r w hy
    let q : T.val.Walk (f y) r := (pathTo T y r).tail.copy hfy.symm rfl
    have hq : q.IsPath := by simpa [q] using htail_isPath
    have hq_eq : q = pathTo T (f y) r := pathTo_unique T q hq
    have hlen_tail : (pathTo T y r).tail.length = (pathTo T (f y) r).length := by
      rw [← hq_eq, SimpleGraph.Walk.length_copy]
    rw [← hlen_tail]
    exact SimpleGraph.Walk.length_tail_add_one hnotnil
  have hiter : ∀ m : ℕ, 0 < m →
      f^[m] x ∈ (pathTo T r w).support ∨ (pathTo T (f^[m] x) r).length < (pathTo T x r).length := by
    intro m hm
    induction m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · right
        have := hstep x hx
        simpa [Function.iterate_one] using Nat.lt_of_succ_le (le_of_eq this)
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        rcases ih hmpos with hmem | hlt
        · left
          rw [Function.iterate_succ_apply']
          exact joyalToFun_mem_support_of_mem T r w hmem
        · by_cases hcur : f^[m] x ∈ (pathTo T r w).support
          · left
            rw [Function.iterate_succ_apply']
            exact joyalToFun_mem_support_of_mem T r w hcur
          · right
            rw [Function.iterate_succ_apply']
            have := hstep _ hcur
            omega
  rintro ⟨k, hk, hkx⟩
  rcases hiter k hk with hmem | hlt
  · rw [hkx] at hmem
    exact hx hmem
  · rw [hkx] at hlt
    exact Nat.lt_irrefl _ hlt

lemma periodicSet_joyalToFun {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    periodicSet (joyalToFun T r w) = (pathTo T r w).support.toFinset := by
  ext x
  rw [mem_periodicSet, List.mem_toFinset]
  constructor
  · intro hp
    by_contra hx
    exact joyalToFun_not_periodic_of_not_mem T r w hx hp
  · exact joyalToFun_periodic_of_mem T r w

lemma periodicImageList_joyalToFun {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    periodicImageList (joyalToFun T r w) = (pathTo T r w).support := by
  rw [periodicImageList, sortedPeriodic, periodicSet_joyalToFun]
  exact joyalToFun_map_sorted T r w

/-! ### Inverse map -/

def joyalAdj {n : ℕ} (f : Fin n → Fin n) (u v : Fin n) : Prop :=
  (∃ (i : ℕ) (_hi : i + 1 < (periodicImageList f).length),
    (u = (periodicImageList f)[i] ∧ v = (periodicImageList f)[i + 1]) ∨
    (u = (periodicImageList f)[i + 1] ∧ v = (periodicImageList f)[i])) ∨
  (u ∉ periodicSet f ∧ f u = v) ∨
  (v ∉ periodicSet f ∧ f v = u)

lemma joyalAdj_symm {n : ℕ} (f : Fin n → Fin n) : Std.Symm (joyalAdj f) := by
  refine ⟨fun u v h => ?_⟩
  rcases h with ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨hu, hfu⟩ | ⟨hv, hfv⟩
  · exact Or.inl ⟨i, hi, Or.inr ⟨hv, hu⟩⟩
  · exact Or.inl ⟨i, hi, Or.inl ⟨hv, hu⟩⟩
  · exact Or.inr (Or.inr ⟨hu, hfu⟩)
  · exact Or.inr (Or.inl ⟨hv, hfv⟩)

lemma joyalAdj_loopless {n : ℕ} (f : Fin n → Fin n) : Std.Irrefl (joyalAdj f) := by
  constructor
  intro u h
  rcases h with ⟨i, hi, ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩⟩ | ⟨hu, hfu⟩ | ⟨hu, hfu⟩
  · have hEq : (periodicImageList f)[i] = (periodicImageList f)[i + 1] := hu1.symm.trans hu2
    have hidx := (periodicImageList_nodup f).getElem_inj_iff.mp hEq
    omega
  · have hEq : (periodicImageList f)[i + 1] = (periodicImageList f)[i] := hu1.symm.trans hu2
    have hidx := (periodicImageList_nodup f).getElem_inj_iff.mp hEq
    omega
  · exact hu (mem_periodicSet.mpr ⟨1, one_pos, by simpa using hfu⟩)
  · exact hu (mem_periodicSet.mpr ⟨1, one_pos, by simpa using hfu⟩)

noncomputable def joyalGraph {n : ℕ} (f : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj := joyalAdj f
  symm := joyalAdj_symm f
  loopless := joyalAdj_loopless f

def walkOfListAux {V : Type*} (G : SimpleGraph V) :
    ∀ (l : List V) (a b : V), l.head? = some a → l.getLast? = some b →
      (∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) →
      { p : G.Walk a b // p.support = l }
  | [], _, _, ha, _, _ => by simp at ha
  | [x], a, b, ha, hb, _ => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    exact ⟨.nil, rfl⟩
  | x :: y :: t, a, b, ha, hb, hadj => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have hb' : (y :: t).getLast? = some b := by
      simpa [List.getLast?_cons_cons] using hb
    have hadj0 : G.Adj x y := by simpa using hadj 0 (by simp)
    have hadjt : ∀ i : ℕ, (hi : i + 1 < (y :: t).length) → G.Adj (y :: t)[i] (y :: t)[i + 1] :=
      fun i hi => hadj (i + 1) (by simpa using hi)
    obtain ⟨q, hq⟩ := walkOfListAux G (y :: t) y b rfl hb' hadjt
    exact ⟨.cons hadj0 q, by simp [hq]⟩

def walkOfList {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    G.Walk (l.head hl) (l.getLast hl) :=
  (walkOfListAux G l (l.head hl) (l.getLast hl)
    (List.head?_eq_some_head hl) (List.getLast?_eq_some_getLast hl) hadj).1

lemma walkOfList_support {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    (walkOfList G l hl hadj).support = l :=
  (walkOfListAux G l (l.head hl) (l.getLast hl)
    (List.head?_eq_some_head hl) (List.getLast?_eq_some_getLast hl) hadj).2

lemma walkOfList_isPath {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hnodup : l.Nodup) (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    (walkOfList G l hl hadj).IsPath :=
  (SimpleGraph.Walk.isPath_def _).mpr (by rw [walkOfList_support]; exact hnodup)

lemma joyalGraph_connected {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    (joyalGraph f).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let L := periodicImageList f
  have hL : L ≠ [] := periodicImageList_ne_nil hn f
  let r := L.head hL
  have hL_reach : ∀ i : ℕ, (hi : i < L.length) → (joyalGraph f).Reachable r (L[i]'hi) := by
    intro i hi
    induction i with
    | zero =>
      have : L[0]'hi = r := (List.head_eq_getElem_zero hL).symm
      rw [this]
    | succ i ih =>
      have hi' : i < L.length := Nat.lt_of_succ_lt hi
      have hadj : (joyalGraph f).Adj (L[i]'hi') (L[i + 1]'hi) :=
        Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
      exact (ih hi').trans hadj.reachable
  have h_all_reach : ∀ x : Fin n, (joyalGraph f).Reachable x r := by
    intro x
    obtain ⟨m, hm⟩ := eventually_periodic f x
    induction m generalizing x with
    | zero =>
      have hx_mem : x ∈ L := by
        rw [← List.mem_toFinset, periodicImageList_toFinset, mem_periodicSet]
        exact hm
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx_mem
      rw [← hxi]
      exact (hL_reach i hi).symm
    | succ m ih =>
      by_cases hx : x ∈ periodicSet f
      · have hx_mem : x ∈ L := by
          rw [← List.mem_toFinset, periodicImageList_toFinset]
          exact hx
        obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx_mem
        rw [← hxi]
        exact (hL_reach i hi).symm
      · have hadj : (joyalGraph f).Adj x (f x) := Or.inr (Or.inl ⟨hx, rfl⟩)
        have hm' : IsPeriodic f (f^[m] (f x)) := by
          rwa [← Function.iterate_succ_apply f m x]
        exact hadj.reachable.trans (ih (f x) hm')
  exact SimpleGraph.Connected.mk fun u v => (h_all_reach u).trans (h_all_reach v).symm

lemma joyalGraph_card_edgeSet {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    Nat.card (joyalGraph f).edgeSet + 1 = n := by
  classical
  let _ := Fintype.ofFinite (joyalGraph f).edgeSet
  let E₁ : Finset (Sym2 (Fin n)) :=
    Finset.univ.image (fun i : Fin ((periodicImageList f).length - 1) =>
      s((periodicImageList f)[i.val], (periodicImageList f)[i.val + 1]))
  let E₂ : Finset (Sym2 (Fin n)) :=
    (Finset.univ.filter (fun x : Fin n => x ∉ periodicSet f)).image (fun x => s(x, f x))
  have hedge : (joyalGraph f).edgeFinset = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    change joyalAdj f u v ↔ _
    constructor
    · rintro (⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · left
        refine Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩
      · left
        refine Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, Sym2.eq_swap⟩
      · right
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · right
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Sym2.eq_swap⟩
    · intro h
      rcases h with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        rw [Sym2.eq_iff] at hi
        exact Or.inl ⟨i.val, by have := i.isLt; omega, by tauto⟩
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h2
        rw [Finset.mem_filter] at hx
        rw [Sym2.eq_iff] at hxe
        rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hx.2, rfl⟩)
        · exact Or.inr (Or.inr ⟨hx.2, rfl⟩)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp he2
    rw [Finset.mem_filter] at hx
    rw [Sym2.eq_iff] at hxe
    have hxL : x ∈ periodicImageList f := by
      rcases hxe with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.getElem_mem _
    have hxS : x ∈ periodicSet f := by
      rw [← periodicImageList_toFinset f, List.mem_toFinset]
      exact hxL
    exact hx.2 hxS
  have hE1 : E₁.card = (periodicImageList f).length - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · ext
        exact (periodicImageList_nodup f).getElem_inj_iff.mp h1
      · have hi1 := (periodicImageList_nodup f).getElem_inj_iff.mp h1
        have hi2 := (periodicImageList_nodup f).getElem_inj_iff.mp h2
        omega
  have hE2 : E₂.card = n - (periodicSet f).card := by
    have hinj : Set.InjOn (fun x : Fin n => s(x, f x))
        (Finset.univ.filter (fun x : Fin n => x ∉ periodicSet f) : Set (Fin n)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        apply hx.2
        rw [mem_periodicSet]
        refine ⟨2, by omega, ?_⟩
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [h2, ← h1]
    rw [Finset.card_image_of_injOn hinj]
    have hcomp : Finset.univ.filter (fun x : Fin n => x ∉ periodicSet f) = (periodicSet f)ᶜ := by
      ext x
      simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
  have hSpos : 1 ≤ (periodicSet f).card := (periodicSet_nonempty hn f).card_pos
  have hSle : (periodicSet f).card ≤ n := by simpa using Finset.card_le_univ (periodicSet f)
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    hedge, Finset.card_union_of_disjoint hdisj, hE1, hE2, periodicImageList_length f]
  omega

lemma joyalGraph_isTree {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    (joyalGraph f).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨joyalGraph_connected hn f, ?_⟩
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
  exact joyalGraph_card_edgeSet hn f

noncomputable def joyalInvFun {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    LabelledTree n × Fin n × Fin n :=
  let L := periodicImageList f
  let hL := periodicImageList_ne_nil hn f
  (⟨joyalGraph f, joyalGraph_isTree hn f⟩, L.head hL, L.getLast hL)

lemma joyalToFun_joyalInvFun {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    let p := joyalInvFun hn f
    joyalToFun p.1 p.2.1 p.2.2 = f := by
  intro p
  let L := periodicImageList f
  have hL : L ≠ [] := periodicImageList_ne_nil hn f
  have hadj_L : ∀ i : ℕ, (hi : i + 1 < L.length) → (joyalGraph f).Adj L[i] L[i + 1] :=
    fun i hi => Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
  let qL : (joyalGraph f).Walk (L.head hL) (L.getLast hL) := walkOfList (joyalGraph f) L hL hadj_L
  have hqL_isPath : qL.IsPath := walkOfList_isPath (joyalGraph f) L hL (periodicImageList_nodup f) hadj_L
  have hpath_rw : pathTo p.1 p.2.1 p.2.2 = qL := (pathTo_unique p.1 qL hqL_isPath).symm
  have hsupp : (pathTo p.1 p.2.1 p.2.2).support = L := by
    rw [hpath_rw]
    exact walkOfList_support (joyalGraph f) L hL hadj_L
  have htoFinset : (pathTo p.1 p.2.1 p.2.2).support.toFinset = periodicSet f := by
    rw [hsupp]
    exact periodicImageList_toFinset f
  funext x
  by_cases hx : x ∈ periodicSet f
  · have hx_supp : x ∈ (pathTo p.1 p.2.1 p.2.2).support := by
      rw [← List.mem_toFinset, htoFinset]
      exact hx
    rw [joyalToFun_of_mem p.1 p.2.1 p.2.2 hx_supp]
    let S_sorted := (pathTo p.1 p.2.1 p.2.2).support.toFinset.sort (· ≤ ·)
    have hS_sorted : S_sorted = sortedPeriodic f := by
      dsimp [S_sorted, sortedPeriodic]
      rw [htoFinset]
    have hidx_lt : S_sorted.idxOf x < S_sorted.length :=
      List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (htoFinset ▸ hx))
    have hget : S_sorted[S_sorted.idxOf x]'hidx_lt = x := List.getElem_idxOf hidx_lt
    have hL_eq : L = S_sorted.map f := by
      dsimp [L, periodicImageList]
      rw [hS_sorted]
    have hidx_L : S_sorted.idxOf x < L.length := by
      rw [hL_eq, List.length_map]
      exact hidx_lt
    have hget_L : L[S_sorted.idxOf x]'hidx_L = f x := by
      simp only [hL_eq, List.getElem_map, hget]
    convert hget_L using 2
  · have hx_not_supp : x ∉ (pathTo p.1 p.2.1 p.2.2).support := by
      rw [← List.mem_toFinset, htoFinset]
      exact hx
    rw [joyalToFun_of_not_mem p.1 p.2.1 p.2.2 hx_not_supp]
    classical
    have hev := eventually_periodic f x
    let m := Nat.find hev
    have hm_spec : IsPeriodic f (f^[m] x) := Nat.find_spec hev
    have hm_min : ∀ k < m, ¬ IsPeriodic f (f^[k] x) := fun k hk => Nat.find_min hev hk
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      apply hx
      rw [mem_periodicSet]
      simpa [hm0] using hm_spec
    let s := f^[m] x
    have hsS : s ∈ periodicSet f := mem_periodicSet.mpr hm_spec
    have hsL : s ∈ L := by
      rw [← List.mem_toFinset]
      exact (periodicImageList_toFinset f).symm ▸ hsS
    let idx := L.idxOf s
    have hidx_lt : idx < L.length := List.idxOf_lt_length_iff.mpr hsL
    have hL_idx : L[idx]'hidx_lt = s := List.getElem_idxOf hidx_lt
    let tail1 : List (Fin n) := (List.range m).map (fun k => f^[k] x)
    let tail2 : List (Fin n) := (L.take (idx + 1)).reverse
    let full : List (Fin n) := tail1 ++ tail2
    have htail1_not_S : ∀ y ∈ tail1, y ∉ periodicSet f := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      rw [List.mem_range] at hk
      rw [mem_periodicSet]
      exact hm_min k hk
    have htail2_in_S : ∀ y ∈ tail2, y ∈ periodicSet f := by
      intro y hy
      rw [List.mem_reverse] at hy
      have hyL : y ∈ L := List.mem_of_mem_take hy
      rw [← periodicImageList_toFinset f, List.mem_toFinset]
      exact hyL
    have htail1_nodup : tail1.Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_range)]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      wlog hlt : a < b generalizing a b
      · rcases eq_or_lt_of_le (le_of_not_gt hlt) with rfl | hgt
        · rfl
        · exact (this b hb a ha hab.symm hgt).symm
      exfalso
      apply hm_min a ha
      refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact hab.symm
    have htail2_nodup : tail2.Nodup :=
      List.nodup_reverse.mpr ((periodicImageList_nodup f).take)
    have hfull_nodup : full.Nodup :=
      List.nodup_append.mpr ⟨htail1_nodup, htail2_nodup, fun y hy1 z hy2 h =>
        htail1_not_S y hy1 (h ▸ htail2_in_S z hy2)⟩
    have hfull_ne : full ≠ [] := by
      have : tail1 ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [tail1] at this
        omega
      exact List.append_ne_nil_of_left_ne_nil this tail2
    have htail1_len : tail1.length = m := by simp [tail1]
    have htail2_len : tail2.length = idx + 1 := by
      simp only [tail2, List.length_reverse, List.length_take]
      omega
    have hfull_len : full.length = m + (idx + 1) := by
      simp [full, htail1_len, htail2_len]
    have hfull_head : full.head hfull_ne = x := by
      have h0 : 0 < full.length := by omega
      rw [List.head_eq_getElem_zero hfull_ne]
      have h0t : 0 < tail1.length := by omega
      rw [List.getElem_append_left h0t]
      simp [tail1]
    have hfull_last : full.getLast hfull_ne = p.2.1 := by
      rw [List.getLast_eq_getElem hfull_ne]
      have hlast : tail2.length ≠ 0 := by omega
      have h1 : tail1.length ≤ full.length - 1 := by omega
      rw [List.getElem_append_right h1]
      have hidx_eq : full.length - 1 - tail1.length = idx := by omega
      simp only [hidx_eq, tail2, List.getElem_reverse]
      have htake_len : (L.take (idx + 1)).length = idx + 1 := by
        rw [List.length_take]
        omega
      rw [List.getElem_take]
      simp only [htake_len, Nat.add_sub_cancel, Nat.sub_self]
      exact (List.head_eq_getElem_zero hL).symm
    have hfull_adj : ∀ i : ℕ, (hi : i + 1 < full.length) →
        (joyalGraph f).Adj full[i] full[i + 1] := by
      intro i hi
      by_cases hi1 : i + 1 < m
      · have ha : i < tail1.length := by omega
        have hb : i + 1 < tail1.length := by omega
        rw [List.getElem_append_left ha, List.getElem_append_left hb]
        simp only [tail1, List.getElem_map, List.getElem_range]
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [mem_periodicSet]
          exact hm_min i (by omega)
        · rw [Function.iterate_succ_apply']
      · by_cases hi2 : i < m
        · have him : i = m - 1 := by omega
          have ha : i < tail1.length := by omega
          have hb : tail1.length ≤ i + 1 := by omega
          rw [List.getElem_append_left ha, List.getElem_append_right hb]
          have h0 : i + 1 - tail1.length = 0 := by omega
          simp only [tail1, List.getElem_map, List.getElem_range, h0, tail2, List.getElem_reverse]
          have htake_len : (L.take (idx + 1)).length = idx + 1 := by
            rw [List.length_take]; omega
          simp only [htake_len, Nat.sub_zero, List.getElem_take, Nat.add_sub_cancel]
          rw [hL_idx]
          refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · rw [mem_periodicSet]
            exact hm_min i hi2
          · rw [← Function.iterate_succ_apply' f i x, him, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hm_pos]
        · have ha : tail1.length ≤ i := by omega
          have hb : tail1.length ≤ i + 1 := by omega
          rw [List.getElem_append_right ha, List.getElem_append_right hb]
          simp only [tail2, List.getElem_reverse]
          have htake_len : (L.take (idx + 1)).length = idx + 1 := by
            rw [List.length_take]; omega
          simp only [htake_len, Nat.add_sub_cancel, List.getElem_take]
          let j := idx - (i + 1 - tail1.length)
          have hj : j + 1 < L.length := by omega
          refine Or.inl ⟨j, hj, Or.inr ⟨?_, ?_⟩⟩
          · congr 1; omega
          · congr 1
    let q : (joyalGraph f).Walk (full.head hfull_ne) (full.getLast hfull_ne) :=
      walkOfList (joyalGraph f) full hfull_ne hfull_adj
    let q' : (joyalGraph f).Walk x p.2.1 := q.copy hfull_head hfull_last
    have hq'_isPath : q'.IsPath := by
      simpa [q'] using walkOfList_isPath (joyalGraph f) full hfull_ne hfull_nodup hfull_adj
    have hpath_xr : pathTo p.1 x p.2.1 = q' := (pathTo_unique p.1 q' hq'_isPath).symm
    have hsupp_q' : q'.support = full := by
      rw [SimpleGraph.Walk.support_copy]
      exact walkOfList_support (joyalGraph f) full hfull_ne hfull_adj
    have hsupp_xr : (pathTo p.1 x p.2.1).support = full := by
      rw [hpath_xr]
      exact hsupp_q'
    have hnotnil : ¬ (pathTo p.1 x p.2.1).Nil := by
      apply SimpleGraph.Walk.not_nil_of_ne
      rintro rfl
      apply hx
      rw [← periodicImageList_toFinset f, List.mem_toFinset]
      exact List.head_mem hL
    have hfull1 : 1 < full.length := by omega
    have hsupp1 : 1 < (pathTo p.1 x p.2.1).support.length := by
      rw [hsupp_xr]
      exact hfull1
    have hsnd_eq : ∀ {u v : Fin n} (w : p.1.val.Walk u v) (hw : ¬ w.Nil)
        (h1 : 1 < w.support.length), w.snd = w.support[1]'h1 := by
      intro u v w hw h1
      cases w with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hw
      | cons _ q => simp [SimpleGraph.Walk.support_cons]
    rw [hsnd_eq _ hnotnil hsupp1]
    have hget1 : (pathTo p.1 x p.2.1).support[1]'hsupp1 = full[1]'hfull1 := by
      congr 1
    rw [hget1]
    by_cases hm1 : m = 1
    · have hle : tail1.length ≤ 1 := by omega
      rw [List.getElem_append_right hle]
      have h0 : 1 - tail1.length = 0 := by omega
      simp only [h0, tail2, List.getElem_reverse]
      have htake_len : (L.take (idx + 1)).length = idx + 1 := by
        rw [List.length_take]; omega
      simp only [htake_len, Nat.sub_zero, List.getElem_take, Nat.add_sub_cancel, hL_idx]
      simp [s, hm1]
    · have hlt1 : 1 < tail1.length := by omega
      rw [List.getElem_append_left hlt1]
      simp [tail1]

lemma walk_adj_getElem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ) (hk : k + 1 < p.support.length),
      G.Adj p.support[k] p.support[k + 1]
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons hadj q, 0, _ => by
    simpa [SimpleGraph.Walk.support_cons] using hadj
  | _, _, .cons _ q, k + 1, hk => by
    have hk' : k + 1 < q.support.length := by
      simpa [SimpleGraph.Walk.support_cons] using hk
    simpa [SimpleGraph.Walk.support_cons] using walk_adj_getElem_support q k hk'

lemma joyalInvFun_joyalToFun {n : ℕ} (hn : 1 ≤ n) (T : LabelledTree n) (r w : Fin n) :
    joyalInvFun hn (joyalToFun T r w) = (T, r, w) := by
  let f := joyalToFun T r w
  have hL_eq : periodicImageList f = (pathTo T r w).support := periodicImageList_joyalToFun T r w
  have hS_eq : periodicSet f = (pathTo T r w).support.toFinset := periodicSet_joyalToFun T r w
  have hG_le : joyalGraph f ≤ T.val := by
    intro u v huv
    rcases huv with ⟨i, hi, hpair⟩ | ⟨hu, hfu⟩ | ⟨hv, hfv⟩
    · have hk : i + 1 < (pathTo T r w).support.length := by simpa [hL_eq] using hi
      have hadj := walk_adj_getElem_support (pathTo T r w) i hk
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [hL_eq] using hadj
      · simpa [hL_eq] using hadj.symm
    · have hu' : u ∉ (pathTo T r w).support := by
        rwa [← List.mem_toFinset, ← hS_eq]
      have hur : u ≠ r := by
        rintro rfl
        exact hu' (SimpleGraph.Walk.start_mem_support _)
      have hnotnil : ¬ (pathTo T u r).Nil := SimpleGraph.Walk.not_nil_of_ne hur
      have hfv : v = (pathTo T u r).snd := by
        rw [← hfu]
        exact joyalToFun_of_not_mem T r w hu'
      rw [hfv]
      exact (pathTo T u r).adj_snd hnotnil
    · have hv' : v ∉ (pathTo T r w).support := by
        rwa [← List.mem_toFinset, ← hS_eq]
      have hvr : v ≠ r := by
        rintro rfl
        exact hv' (SimpleGraph.Walk.start_mem_support _)
      have hnotnil : ¬ (pathTo T v r).Nil := SimpleGraph.Walk.not_nil_of_ne hvr
      have hfu : u = (pathTo T v r).snd := by
        rw [← hfv]
        exact joyalToFun_of_not_mem T r w hv'
      rw [hfu]
      exact ((pathTo T v r).adj_snd hnotnil).symm
  have hG_eq : joyalGraph f = T.val := by
    have hmin := SimpleGraph.isTree_iff_minimal_connected.mp T.property
    exact hmin.eq_of_le (joyalGraph_isTree hn f).connected hG_le
  have hr_eq : (periodicImageList f).head (periodicImageList_ne_nil hn f) = r := by
    have : (pathTo T r w).support.head (SimpleGraph.Walk.support_ne_nil _) = r :=
      SimpleGraph.Walk.head_support _
    simp [hL_eq, this]
  have hw_eq : (periodicImageList f).getLast (periodicImageList_ne_nil hn f) = w := by
    have : (pathTo T r w).support.getLast (SimpleGraph.Walk.support_ne_nil _) = w :=
      SimpleGraph.Walk.getLast_support _
    simp [hL_eq, this]
  exact Prod.ext (Subtype.ext hG_eq) (Prod.ext hr_eq hw_eq)

noncomputable def joyalEquiv {n : ℕ} (hn : 1 ≤ n) :
    (LabelledTree n × Fin n × Fin n) ≃ (Fin n → Fin n) where
  toFun p := joyalToFun p.1 p.2.1 p.2.2
  invFun f := joyalInvFun hn f
  left_inv p := joyalInvFun_joyalToFun hn p.1 p.2.1 p.2.2
  right_inv f := joyalToFun_joyalInvFun hn f

end Step3

section Step4

def HasMinPeriod {n : ℕ} (f : Fin n → Fin n) (x : Fin n) (j : ℕ) : Prop :=
  f^[j + 1] x = x ∧ ∀ m : ℕ, 0 < m → m < j + 1 → f^[m] x ≠ x

lemma hasMinPeriod_unique {n : ℕ} {f : Fin n → Fin n} {x : Fin n} {j₁ j₂ : ℕ}
    (h1 : HasMinPeriod f x j₁) (h2 : HasMinPeriod f x j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact h2.2 (j₁ + 1) (Nat.succ_pos j₁) (by omega) h1.1
  · exact h1.2 (j₂ + 1) (Nat.succ_pos j₂) (by omega) h2.1

lemma isPeriodic_iff_exists_hasMinPeriod {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    IsPeriodic f x ↔ ∃ j ∈ Finset.range n, HasMinPeriod f x j := by
  classical
  constructor
  · intro hx
    let k := Nat.find hx
    have hk_spec : 0 < k ∧ f^[k] x = x := Nat.find_spec hx
    have hk_min : ∀ m < k, ¬ (0 < m ∧ f^[m] x = x) := fun m hm => Nat.find_min hx hm
    have hinj : Function.Injective (fun a : Fin k => f^[a.val] x) := by
      intro a b hab
      wlog hlt : a.val < b.val generalizing a b
      · rcases eq_or_lt_of_le (le_of_not_gt hlt) with h | hgt
        · exact Fin.ext h.symm
        · exact (this (a := b) (b := a) hab.symm hgt).symm
      exfalso
      dsimp only at hab
      have hpos : 0 < a.val + (k - b.val) := by omega
      have hlt_k : a.val + (k - b.val) < k := by omega
      apply hk_min (a.val + (k - b.val)) hlt_k
      refine ⟨hpos, ?_⟩
      rw [Nat.add_comm, Function.iterate_add_apply, hab, ← Function.iterate_add_apply,
        Nat.sub_add_cancel b.isLt.le, hk_spec.2]
    have hkn : k ≤ n := by
      simpa using Fintype.card_le_of_injective _ hinj
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    refine ⟨?_, fun m hm1 hm2 => ?_⟩
    · rw [Nat.sub_add_cancel hk_spec.1]
      exact hk_spec.2
    · intro heq
      exact hk_min m (by omega) ⟨hm1, heq⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨j + 1, Nat.succ_pos j, hj.1⟩

noncomputable def minPeriodInvFun {n : ℕ} (x : Fin n) (j : ℕ)
    (seq : Fin j ↪ {y : Fin n // y ≠ x})
    (rest : {y : Fin n // y ≠ x ∧ ∀ i : Fin j, (seq i).val ≠ y} → Fin n) (y : Fin n) : Fin n := by
  classical
  exact if hy : y = x then
    if h0 : 0 < j then (seq ⟨0, h0⟩).val else x
  else if hmem : ∃ i : Fin j, (seq i).val = y then
    let i := Classical.choose hmem
    if hi : i.val + 1 < j then (seq ⟨i.val + 1, hi⟩).val else x
  else
    rest ⟨y, hy, fun i hi => hmem ⟨i, hi⟩⟩

lemma minPeriodInvFun_iterate {n : ℕ} (x : Fin n) {j : ℕ}
    (seq : Fin j ↪ {y : Fin n // y ≠ x})
    (rest : {y : Fin n // y ≠ x ∧ ∀ i : Fin j, (seq i).val ≠ y} → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ j),
      (minPeriodInvFun x j seq rest)^[k] x =
        if hk0 : k = 0 then x else (seq ⟨k - 1, by omega⟩).val := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      dsimp only [minPeriodInvFun]
      rw [dif_pos rfl, dif_pos (by omega : 0 < j)]
    · rw [dif_neg hk0, dif_neg (Nat.succ_ne_zero k)]
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let i0 : Fin j := ⟨k - 1, by omega⟩
      have hne : (seq i0).val ≠ x := (seq i0).prop
      dsimp only [minPeriodInvFun]
      rw [dif_neg hne]
      have hmem : ∃ i : Fin j, (seq i).val = (seq i0).val := ⟨i0, rfl⟩
      rw [dif_pos hmem]
      have hch : Classical.choose hmem = i0 := by
        apply seq.injective
        exact Subtype.ext (Classical.choose_spec hmem)
      rw [hch]
      have hlt : i0.val + 1 < j := by dsimp [i0]; omega
      rw [dif_pos hlt]
      exact congrArg (fun a : Fin j => (seq a).val) (Fin.ext (by dsimp [i0]; omega))

lemma minPeriodInvFun_hasMinPeriod {n : ℕ} (x : Fin n) {j : ℕ}
    (seq : Fin j ↪ {y : Fin n // y ≠ x})
    (rest : {y : Fin n // y ≠ x ∧ ∀ i : Fin j, (seq i).val ≠ y} → Fin n) :
    HasMinPeriod (minPeriodInvFun x j seq rest) x j := by
  refine ⟨?_, fun m hm1 hm2 => ?_⟩
  · rw [Function.iterate_succ_apply', minPeriodInvFun_iterate x seq rest j le_rfl]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [↓reduceDIte]
      dsimp only [minPeriodInvFun]
      rw [dif_pos rfl, dif_neg (Nat.lt_irrefl 0)]
    · rw [dif_neg hj0]
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      let i0 : Fin j := ⟨j - 1, by omega⟩
      have hne : (seq i0).val ≠ x := (seq i0).prop
      dsimp only [minPeriodInvFun]
      rw [dif_neg hne]
      have hmem : ∃ i : Fin j, (seq i).val = (seq i0).val := ⟨i0, rfl⟩
      rw [dif_pos hmem]
      have hch : Classical.choose hmem = i0 := by
        apply seq.injective
        exact Subtype.ext (Classical.choose_spec hmem)
      rw [hch]
      have hnlt : ¬ (i0.val + 1 < j) := by dsimp [i0]; omega
      rw [dif_neg hnlt]
  · rw [minPeriodInvFun_iterate x seq rest m (by omega)]
    rw [dif_neg hm1.ne']
    exact (seq _).prop

lemma sigma_fun_ext_aux {α : Type*} {P : α → Type*} {β : Type*}
    {a₁ a₂ : α} (ha : a₁ = a₂) {f₁ : P a₁ → β} {f₂ : P a₂ → β}
    (hf : ∀ x₂ : P a₂, f₁ (cast (congrArg P ha.symm) x₂) = f₂ x₂) :
    (⟨a₁, f₁⟩ : Σ a, P a → β) = ⟨a₂, f₂⟩ := by
  subst ha
  congr 1
  exact funext hf

lemma subtype_cast_val {α β : Type*} {Q : α → β → Prop} {a₁ a₂ : α} (h : a₁ = a₂)
    (x : {b : β // Q a₁ b}) :
    (cast (congrArg (fun a => {b : β // Q a b}) h) x).1 = x.1 := by
  subst h
  rfl

noncomputable def minPeriodEquiv {n : ℕ} (x : Fin n) (j : ℕ) :
    {f : Fin n → Fin n // HasMinPeriod f x j} ≃
      Σ (seq : Fin j ↪ {y : Fin n // y ≠ x}),
        ({y : Fin n // y ≠ x ∧ ∀ i : Fin j, (seq i).val ≠ y} → Fin n) where
  toFun f :=
    ⟨⟨fun i => ⟨f.1^[i.val + 1] x, f.2.2 (i.val + 1) (Nat.succ_pos _) (by omega)⟩, by
      intro a b hab
      wlog hlt : a.val < b.val generalizing a b
      · rcases eq_or_lt_of_le (le_of_not_gt hlt) with h | hgt
        · exact Fin.ext h.symm
        · exact (this (a := b) (b := a) hab.symm hgt).symm
      exfalso
      have hab' : f.1^[a.val + 1] x = f.1^[b.val + 1] x := congrArg Subtype.val hab
      have hpos : 0 < (j - b.val) + (a.val + 1) := by omega
      have hlt_j : (j - b.val) + (a.val + 1) < j + 1 := by omega
      apply f.2.2 ((j - b.val) + (a.val + 1)) hpos hlt_j
      rw [Function.iterate_add_apply, hab', ← Function.iterate_add_apply]
      have hsum : (j - b.val) + (b.val + 1) = j + 1 := by omega
      rw [hsum, f.2.1]⟩,
     fun y => f.1 y.1⟩
  invFun p := ⟨minPeriodInvFun x j p.1 p.2, minPeriodInvFun_hasMinPeriod x p.1 p.2⟩
  left_inv f := by
    apply Subtype.ext
    funext y
    dsimp only [minPeriodInvFun]
    by_cases hy : y = x
    · rw [dif_pos hy]
      subst hy
      split_ifs with h0
      · simp
      · have hj0 : j = 0 := by omega
        subst hj0
        simpa using f.2.1.symm
    · rw [dif_neg hy]
      by_cases hmem : ∃ i : Fin j, f.1^[i.val + 1] x = y
      · split_ifs with hmem' hi
        · have hi_eq : f.1^[(Classical.choose hmem').val + 1] x = y := by
            simpa using Classical.choose_spec hmem'
          change f.1^[(Classical.choose hmem').val + 1 + 1] x = f.1 y
          rw [Function.iterate_succ_apply', hi_eq]
        · have hi_eq : f.1^[(Classical.choose hmem').val + 1] x = y := by
            simpa using Classical.choose_spec hmem'
          have hij : (Classical.choose hmem').val + 1 = j := by omega
          calc x = f.1^[j + 1] x := f.2.1.symm
            _ = f.1^[(Classical.choose hmem').val + 1 + 1] x := by rw [hij]
            _ = f.1 y := by rw [Function.iterate_succ_apply', hi_eq]
        · exfalso
          apply hmem'
          simpa using hmem
      · rw [dif_neg (by simpa using hmem)]
  right_inv p := by
    rcases p with ⟨seq, rest⟩
    let seq' : Fin j ↪ {y : Fin n // y ≠ x} :=
      ⟨fun i => ⟨(minPeriodInvFun x j seq rest)^[i.val + 1] x,
          (minPeriodInvFun_hasMinPeriod x seq rest).2 (i.val + 1) (Nat.succ_pos _) (by omega)⟩,
       fun a b hab => by
         wlog hlt : a.val < b.val generalizing a b
         · rcases eq_or_lt_of_le (le_of_not_gt hlt) with h | hgt
           · exact Fin.ext h.symm
           · exact (this (a := b) (b := a) hab.symm hgt).symm
         exfalso
         have hab' : (minPeriodInvFun x j seq rest)^[a.val + 1] x =
             (minPeriodInvFun x j seq rest)^[b.val + 1] x := congrArg Subtype.val hab
         have hpos : 0 < (j - b.val) + (a.val + 1) := by omega
         have hlt_j : (j - b.val) + (a.val + 1) < j + 1 := by omega
         apply (minPeriodInvFun_hasMinPeriod x seq rest).2 ((j - b.val) + (a.val + 1)) hpos hlt_j
         rw [Function.iterate_add_apply, hab', ← Function.iterate_add_apply]
         have hsum : (j - b.val) + (b.val + 1) = j + 1 := by omega
         rw [hsum, (minPeriodInvFun_hasMinPeriod x seq rest).1]⟩
    have hseq : seq' = seq := by
      apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      change (minPeriodInvFun x j seq rest)^[i.val + 1] x = (seq i).1
      rw [minPeriodInvFun_iterate x seq rest (i.val + 1) (by omega)]
      simp
    refine @sigma_fun_ext_aux (Fin j ↪ {y : Fin n // y ≠ x})
      (fun s => {y : Fin n // y ≠ x ∧ ∀ i : Fin j, (s i).val ≠ y})
      (Fin n) seq' seq hseq (fun y => minPeriodInvFun x j seq rest y.1) rest fun y₂ => ?_
    have hcast : (cast (congrArg (fun s : Fin j ↪ {y : Fin n // y ≠ x} =>
        {y : Fin n // y ≠ x ∧ ∀ i : Fin j, (s i).val ≠ y}) hseq.symm) y₂).1 = y₂.1 :=
      @subtype_cast_val (Fin j ↪ {y : Fin n // y ≠ x}) (Fin n)
        (fun s y => y ≠ x ∧ ∀ i : Fin j, (s i).val ≠ y) seq seq' hseq.symm y₂
    rw [hcast]
    dsimp only [minPeriodInvFun]
    rw [dif_neg y₂.2.1]
    have hmem : ¬ ∃ i : Fin j, (seq i).val = y₂.1 := by
      rintro ⟨i, hi⟩
      exact y₂.2.2 i hi
    rw [dif_neg hmem]

lemma card_hasMinPeriod {n : ℕ} (x : Fin n) {j : ℕ} (_hj : j < n) :
    Nat.card {f : Fin n → Fin n // HasMinPeriod f x j} =
      (n - 1).descFactorial j * n ^ (n - 1 - j) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (minPeriodEquiv x j), Fintype.card_sigma]
  have hfiber : ∀ seq : Fin j ↪ {y : Fin n // y ≠ x},
      Fintype.card ({y : Fin n // y ≠ x ∧ ∀ i : Fin j, (seq i).val ≠ y} → Fin n) =
        n ^ (n - 1 - j) := by
    intro seq
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    let S : Finset (Fin n) := insert x (Finset.univ.image (fun i : Fin j => (seq i).val))
    have hcard_S : S.card = 1 + j := by
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_image_of_injective _ (fun a b hab => seq.injective (Subtype.ext hab)),
          Finset.card_univ, Fintype.card_fin]
        omega
      · intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact (seq i).prop hi
    have hsub : Fintype.card {y : Fin n // y ≠ x ∧ ∀ i : Fin j, (seq i).val ≠ y} =
        Fintype.card {y : Fin n // y ∈ Sᶜ} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun y => ?_)
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, not_or, not_exists]
    rw [hsub, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard_S]
    omega
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have hcompl : Fintype.card {y : Fin n // y ≠ x} = n - 1 := by
    have h : Fintype.card {y : Fin n // y ≠ x} = Fintype.card {y : Fin n // y ∈ ({x} : Finset (Fin n))ᶜ} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun y => by simp)
    rw [h, Fintype.card_coe, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [hcompl]

lemma sum_periodicSet_card (n : ℕ) :
    ∑ f : Fin n → Fin n, (periodicSet f).card =
      n * ∑ j ∈ Finset.range n, (n - 1).descFactorial j * n ^ (n - 1 - j) := by
  classical
  have h1 : ∑ f : Fin n → Fin n, (periodicSet f).card =
      ∑ f : Fin n → Fin n, ∑ x : Fin n, if IsPeriodic f x then 1 else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [periodicSet, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ x : Fin n,
      (∑ f : Fin n → Fin n, if IsPeriodic f x then 1 else 0) =
        ∑ j ∈ Finset.range n, (n - 1).descFactorial j * n ^ (n - 1 - j) := by
    intro x
    have hsum : (∑ f : Fin n → Fin n, if IsPeriodic f x then 1 else 0) =
        ∑ f : Fin n → Fin n, ∑ j ∈ Finset.range n, if HasMinPeriod f x j then 1 else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hp : IsPeriodic f x
      · rw [if_pos hp]
        obtain ⟨j0, hj0, hmp0⟩ := (isPeriodic_iff_exists_hasMinPeriod f x).mp hp
        rw [Finset.sum_eq_single j0]
        · rw [if_pos hmp0]
        · intro j _ hjne
          rw [if_neg fun hmp => hjne (hasMinPeriod_unique hmp hmp0)]
        · intro hnot
          exact absurd hj0 hnot
      · rw [if_neg hp]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        rw [if_neg fun hmp => hp ((isPeriodic_iff_exists_hasMinPeriod f x).mpr ⟨j, hj, hmp⟩)]
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.card_filter]
    have hcard : (Finset.univ.filter (fun f : Fin n → Fin n => HasMinPeriod f x j)).card =
        Nat.card {f : Fin n → Fin n // HasMinPeriod f x j} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, card_hasMinPeriod x (Finset.mem_range.mp hj)]
  simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Step4

section Step5

lemma descFactorial_div_pow (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) :
    ((n - 1).descFactorial j : ℚ) / (n : ℚ) ^ j =
      ∏ i ∈ Finset.range j, (1 - ((i + 1 : ℕ) : ℚ) / n) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, pow_succ, Nat.cast_mul]
    have ih' := ih (Nat.lt_of_succ_lt hj)
    have hterm : ((n - 1 - j : ℕ) : ℚ) / (n : ℚ) = 1 - ((j + 1 : ℕ) : ℚ) / n := by
      have hle : j + 1 ≤ n := hj.le
      have hsub : n - 1 - j = n - (j + 1) := by omega
      rw [hsub, Nat.cast_sub hle]
      field_simp
    calc (((n - 1 - j : ℕ) : ℚ) * ((n - 1).descFactorial j : ℚ)) / ((n : ℚ) ^ j * (n : ℚ))
        = (((n - 1).descFactorial j : ℚ) / (n : ℚ) ^ j) * (((n - 1 - j : ℕ) : ℚ) / (n : ℚ)) := by
          ring
      _ = (∏ i ∈ Finset.range j, (1 - ((i + 1 : ℕ) : ℚ) / n)) * (1 - ((j + 1 : ℕ) : ℚ) / n) := by
          rw [ih', hterm]

lemma main_proof (n : ℕ) (hn : 1 ≤ n) : expectedSubtreeSize n = candidate n := by
  classical
  let _ := Fintype.ofFinite (LabelledTree n)
  have heq_card : Fintype.card (LabelledTree n) * n * n = n ^ n := by
    have h := Fintype.card_congr (joyalEquiv hn)
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc] using h
  have hsum_eq :
      (∑ T : LabelledTree n, ∑ r : Fin n, ∑ v : Fin n, (subtreeSize T r v : ℚ)) =
        ∑ f : Fin n → Fin n, ((periodicSet f).card : ℚ) := by
    have hnat :
        (∑ T : LabelledTree n, ∑ r : Fin n, ∑ v : Fin n, subtreeSize T r v) =
          ∑ f : Fin n → Fin n, (periodicSet f).card := by
      simp_rw [sum_subtreeSize]
      have hprod :
          (∑ T : LabelledTree n, ∑ r : Fin n, ∑ w : Fin n, (pathTo T r w).support.length) =
            ∑ p : LabelledTree n × Fin n × Fin n, (pathTo p.1 p.2.1 p.2.2).support.length := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hprod]
      refine Fintype.sum_equiv (joyalEquiv hn) _ _ fun p => ?_
      dsimp only [joyalEquiv, Equiv.coe_fn_mk]
      rw [periodicSet_joyalToFun p.1 p.2.1 p.2.2,
        List.toFinset_card_of_nodup (pathTo_isPath p.1 p.2.1 p.2.2).support_nodup]
    exact_mod_cast hnat
  have hsum_val :
      (∑ f : Fin n → Fin n, ((periodicSet f).card : ℚ)) =
        (n : ℚ) * ∑ j ∈ Finset.range n,
          ((n - 1).descFactorial j : ℚ) * (n : ℚ) ^ (n - 1 - j) := by
    exact_mod_cast sum_periodicSet_card n
  have hden : ((Fintype.card (LabelledTree n) : ℚ) * n * n) = (n : ℚ) ^ n := by
    exact_mod_cast heq_card
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow0 : (n : ℚ) ^ n ≠ 0 := pow_ne_zero n hn0
  unfold expectedSubtreeSize candidate
  rw [hsum_eq, hsum_val, hden, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  rw [← descFactorial_div_pow n j hn hj_lt]
  have hpow_split : (n : ℚ) ^ n = (n : ℚ) * (n : ℚ) ^ (n - 1 - j) * (n : ℚ) ^ j := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hpow_split]
  have hpow1 : (n : ℚ) ^ (n - 1 - j) ≠ 0 := pow_ne_zero _ hn0
  have hpow2 : (n : ℚ) ^ j ≠ 0 := pow_ne_zero _ hn0
  field_simp

end Step5

end MO360434

theorem OMA.solution : type_of% @OMA.S_mo_360434.main :=
  MO360434.main_proof
