import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1
import Mathlib

/-! Decode induced paths by introducing new axes in order of first use. A coordinate
permutation fixing the previously used axes leaves the whole path history unchanged.
The induced-path tail and endpoint arguments adapt @dk8827. -/
namespace SixSnake
open SimpleGraph Finset symmDiff SnakeInBox

variable {V : Type} {G : SimpleGraph V}

private theorem q1 {a b x : V} (p : G.Walk a b)
    (hx : x ∉ p.support) : p.toSubgraph.neighborSet x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hx (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy))

private theorem q2 {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    p.toSubgraph.neighborSet a = if p.Nil then ∅ else {p.snd} := by
  cases p with
  | nil => simp [neighborSet_singletonSubgraph]
  | cons h p =>
    rw [Walk.cons_isPath_iff] at hp
    simp [Subgraph.neighborSet_sup, q1 p hp.2]

private theorem q3 {a b c : V} (h : G.Adj a b) (p : G.Walk b c)
    (hp : (Walk.cons h p).IsPath) (hi : (Walk.cons h p).toSubgraph.IsInduced) :
    p.toSubgraph.IsInduced := by
  have ha := ((Walk.cons_isPath_iff h p).mp hp).2
  intro x hx y hy hxy
  have hfull : (Walk.cons h p).toSubgraph.Adj x y :=
    hi ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [p.mem_verts_toSubgraph.mp hx]))
      ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [p.mem_verts_toSubgraph.mp hy])) hxy
  rw [Walk.toSubgraph, Subgraph.sup_adj] at hfull
  refine hfull.resolve_left ?_
  have hxa : x ≠ a := fun e => ha (e ▸ p.mem_verts_toSubgraph.mp hx)
  have hya : y ≠ a := fun e => ha (e ▸ p.mem_verts_toSubgraph.mp hy)
  simp [subgraphOfAdj_adj, Sym2.eq, hxa.symm, hya.symm]

private theorem q4 {n : ℕ} (a b : Finset (Fin n)) :
    (SnakeInBox.Hypercube n).Adj a b ↔ (a ∆ b).card = 1 := by
  rw [SnakeInBox.Hypercube, SimpleGraph.fromRel_adj, symmDiff_comm b a, or_self]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h


abbrev q5 := Finset (Fin 6)
private def code (v : q5) : ℕ := ∑ i ∈ v, 2^i.val
private def q6 (x : ℕ) : ℕ := (1 <<< x) ||| (1 <<< (x ^^^ 1)) ||| (1 <<< (x ^^^ 2)) |||
  (1 <<< (x ^^^ 4)) ||| (1 <<< (x ^^^ 8)) ||| (1 <<< (x ^^^ 16)) ||| (1 <<< (x ^^^ 32))
private theorem q7 : ∀ (v : q5) (i : Fin 6),
    code (v ∆ {i}) = code v ^^^ (2^i.val) := by decide +kernel

private theorem q8 : Function.Injective code := by
  have decode : ∀ x : q5, Finset.univ.filter (fun i : Fin 6 => (code x).testBit i.val) = x := by
    decide +kernel
  intro x y h
  rw [← decode x, ← decode y, h]

private theorem q9 (x y : ℕ) : (q6 x).testBit y = true ↔
    x = y ∨ ∃ i : Fin 6, x ^^^ 2^i.val = y := by
  simp [q6,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,Fin.exists_fin_succ,or_assoc]

private theorem q10 (x y : q5) : (q6 (code x)).testBit (code y) = true ↔
    x = y ∨ (x ∆ y).card = 1 := by
  rw [q9]
  constructor
  · rintro (he | ⟨i,hi⟩)
    · exact Or.inl (q8 he)
    · rw [← q7] at hi
      rw [← q8 hi, symmDiff_symmDiff_cancel_left]
      simp
  · rintro (rfl | h)
    · exact Or.inl rfl
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      refine Or.inr ⟨i,?_⟩
      rw [← q7,← hi,symmDiff_symmDiff_cancel_left]

private def Small (u : ℕ) (v : q5) := ∀ i ∈ v, i.val < u

private structure Frame where
  f : q5 ↪ q5
  dist : ∀ x y, (f x ∆ f y).card = (x ∆ y).card

private theorem q11 (e : Equiv.Perm (Fin 6)) (x y : q5) :
    (x ∆ y).map e.toEmbedding = x.map e.toEmbedding ∆ y.map e.toEmbedding := by
  simp only [Finset.symmDiff_def, Finset.map_union, Finset.map_sdiff]

private def q12 (e : Equiv.Perm (Fin 6)) (f : Frame) : Frame where
  f := f.f.trans ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩
  dist x y := by
    change ((f.f x).map _ ∆ (f.f y).map _).card = _
    rw [← q11, Finset.card_map, f.dist]

private theorem q13 (f : Frame) {u : ℕ} {a b : q5} (h : (Hypercube 6).Adj a b) :
    ∃ (g : Frame) (i : Fin 6), i.val ≤ u ∧
    (∀ z, Small u (f.f z) → g.f z = f.f z) ∧ g.f b = g.f a ∆ {i} := by
  obtain ⟨j,hj⟩ := card_eq_one.mp ((f.dist a b).trans ((q4 _ _).mp h))
  have hb : f.f b = f.f a ∆ {j} := by rw [← hj, symmDiff_symmDiff_cancel_left]
  by_cases hjlt : j.val ≤ u
  · exact ⟨f,j,hjlt,fun _ _ => rfl,hb⟩
  let i : Fin 6 := ⟨u, by omega⟩
  let e := Equiv.swap j i
  refine ⟨q12 e f,i,le_rfl,?_,?_⟩
  · intro z hz
    change (f.f z).map e.toEmbedding = f.f z
    apply Finset.ext
    intro c
    have fixed (t : Fin 6) (ht : t ∈ f.f z) : e t = t := by
      have := hz t ht
      exact Equiv.swap_apply_of_ne_of_ne (by intro eq; subst t; omega)
        (by intro eq; subst t; change u < u at this; omega)
    constructor
    · intro ht
      obtain ⟨t,ht,he⟩ := Finset.mem_map.mp ht
      change e t = c at he
      rwa [← he, fixed t ht]
    · intro ht
      exact Finset.mem_map.mpr ⟨c,ht,fixed c ht⟩
  · change (f.f b).map e.toEmbedding = (f.f a).map e.toEmbedding ∆ {i}
    rw [hb,q11,Finset.map_singleton]
    simp [e]

private def q14 (f : Frame) : List q5 → ℕ
  | [] => 0
  | h :: hs => q14 f hs ||| q6 (code (f.f h))

private theorem q15 (f g : Frame) (hs : List q5)
    (he : ∀ z ∈ hs, f.f z = g.f z) : q14 f hs = q14 g hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [q14, ih (fun z hz => he z (by simp [hz])), he h (by simp)]

private theorem q16 (f : Frame) {hs : List q5} {x : q5}
    (hc : ∀ z ∈ hs, z ≠ x ∧ ¬ (Hypercube 6).Adj z x) :
    (q14 f hs).testBit (code (f.f x)) = false := by
  induction hs with
  | nil => simp [q14]
  | cons z hs ih =>
    rw [q14,Nat.testBit_or,ih (fun y hy => hc y (by simp [hy])),Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro ht
    rcases (q10 _ _).mp ht with he | ha
    · exact (hc z (by simp)).1 (f.f.injective he)
    · rw [f.dist] at ha
      exact (hc z (by simp)).2 ((q4 _ _).mpr ha)

-- Number of introduced coordinate axes, current vertex, and closed neighborhoods of past vertices.
private abbrev q17 := ℕ × ℕ × ℕ
private def q18 (s : q17) : List q17 :=
  let (u,x,ban) := s
  (List.range (min 6 (u+1))).filterMap fun i =>
    let y := x ^^^ (2^i)
    if ban.testBit y then none else some (max u (i+1), y, ban ||| q6 x)
private def q19 (b : ℕ) : ℕ := (0x112122312232334122323342334344512232334233434452334344534454556122323342334344523343445344545562334344534454556344545564556566712232334233434452334344534454556233434453445455634454556455656672334344534454556344545564556566734454556455656674556566756676778 >>> (4*(b%256)))%16
private def q20 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,b => q19 b + q20 k (b >>> 8)

private theorem q21 (b : ℕ) :
    q19 b = ∑ i ∈ Finset.range 8, if b.testBit i then 0 else 1 := by
  have tab : ∀ v : Fin 256, q19 v.val = ∑ i ∈ Finset.range 8,
      if v.val.testBit i then 0 else 1 := by decide +kernel
  let v : Fin 256 := ⟨b%256,Nat.mod_lt _ (by decide)⟩
  calc
    q19 b = q19 v.val := by simp [q19,v]
    _ = _ := (tab v).trans (Finset.sum_congr rfl (by
      intro i hi
      change (if (b % 2^8).testBit i then _ else _) = _
      rw [Nat.testBit_mod_two_pow b 8 i]; simp [Finset.mem_range.mp hi]))

private theorem q22 (k b : ℕ) : q20 k b =
    ∑ i ∈ Finset.range (8*k), if b.testBit i then 0 else 1 := by
  induction k generalizing b with
  | zero => simp [q20]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (8*k), Finset.sum_range_add, q20, q21, ih]
    simp only [Nat.testBit_shiftRight]

private theorem q23 {a b : q5} (p : (Hypercube 6).Walk a b) (hp : p.IsPath)
    (f : Frame) (hs : List q5)
    (hc : ∀ x ∈ p.support, x ≠ a → ∀ z ∈ hs, z ≠ x ∧ ¬ (Hypercube 6).Adj z x) :
    p.length ≤ q20 8 (q14 f hs) := by
  have limit : ∀ x : q5, code x < 64 := by decide +kernel
  let E := p.support.toFinset.erase a
  have hcard : E.card = p.length := by
    simp [E,Finset.card_erase_of_mem, List.toFinset_card_of_nodup hp.support_nodup]
  let A := (Finset.range 64).filter (fun i => (q14 f hs).testBit i = false)
  have sub : E.image (fun v => code (f.f v)) ⊆ A := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (limit _), q16 f (hc v (List.mem_toFinset.mp hm) hne)⟩
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ he => f.f.injective (q8 he)),hcard] at hh
  convert hh using 1
  rw [q22]
  simp only [A, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases (q14 f hs).testBit i <;> decide

private def q24 : ℕ → q17 → Bool
  | 0, _ => true
  | k+1, s => decide (k ≤ q20 8 (s.2.2 ||| q6 s.2.1)) && (q18 s).any (q24 k)

private theorem q25 {k : ℕ} {a b : q5} (p : (Hypercube 6).Walk a b)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (hk : k ≤ p.length)
    (f : Frame) (u : ℕ) (hs : List q5) (hu : ∀ z ∈ a::hs, Small u (f.f z))
    (hc : ∀ x ∈ p.support, x ≠ a → ∀ z ∈ hs, z ≠ x ∧ ¬ (Hypercube 6).Adj z x) :
    q24 k (u, code (f.f a), q14 f hs) = true := by
  induction k generalizing a b f u hs with
  | zero => rfl
  | succ k ih =>
    cases p with
    | nil => simp at hk
    | @cons a b c h p =>
      obtain ⟨hpath, ha⟩ := (Walk.cons_isPath_iff h p).mp hp
      obtain ⟨g,i,hidx,hfix,hflip⟩ := q13 f (u := u) h
      have he (z) (hz : z ∈ a::hs) := hfix z (hu z hz)
      have hstart := he a (by simp)
      have hhist := q15 g f hs (fun z hz => he z (by simp [hz]))
      have hcode : code (g.f b) = code (f.f a) ^^^ 2^i.val := by rw [hflip, q7,hstart]
      have safe := q16 g (hc b (by simp) h.ne.symm)
      have htail : ∀ x ∈ p.support, x ≠ b → ∀ z ∈ a::hs, z ≠ x ∧ ¬(Hypercube 6).Adj z x := by
        intro x hx hxb z hz
        have hxa : x ≠ a := fun e => ha (e ▸ hx)
        rcases List.mem_cons.mp hz with hz | hz
        · subst z
          refine ⟨hxa.symm,?_⟩
          intro hax
          have hf := hi (Walk.start_mem_verts_toSubgraph (Walk.cons h p))
            ((Walk.cons h p).mem_verts_toSubgraph.mpr (by simp [hx])) hax
          change x ∈ (Walk.cons h p).toSubgraph.neighborSet a at hf
          rw [q2 _ hp] at hf
          exact hxb (by simpa using hf)
        · exact hc x (by simp [hx]) hxa z hz
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true ?_, ?_⟩
      · have bound := q23 p hpath g (a::hs) htail
        simp only [q14,hhist,hstart] at bound
        exact (show k ≤ p.length by simpa using hk).trans bound
      apply List.any_eq_true.mpr
      refine ⟨(max u (i.val+1), code (g.f b), q14 g (a::hs)),?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i.val, List.mem_range.mpr (lt_min i.isLt (by omega)),?_⟩
        simp only [←hcode, ←hhist, safe, Bool.false_eq_true, if_false, q14, hstart]
      apply ih p hpath (q3 h p hp hi) (by simpa using hk)
      · intro z hz t ht
        rcases List.mem_cons.mp hz with hz | hz
        · subst z
          rw [hflip] at ht
          rcases Finset.mem_union.mp (Finset.symmDiff_subset_union ht) with ht | ht
          · rw [hstart] at ht
            exact (hu a (by simp) t ht).trans_le (le_max_left ..)
          · have := Finset.mem_singleton.mp ht
            subst t
            exact (Nat.lt_succ_self _).trans_le (le_max_right ..)
        · rw [he z hz] at ht
          exact (hu z hz t ht).trans_le (le_max_left ..)
      · exact htail

private def q26 : ℕ → q17 → List q17
  | 0, s => [s]
  | h+1, s => (q18 s).flatMap (q26 h)

private theorem q27 (h d : ℕ) (s : q17) (hp : q24 (d+h) s = true) :
    ∃ t ∈ q26 h s, q24 d t = true := by
  induction h generalizing s with
  | zero => exact ⟨s,by simp [q26],hp⟩
  | succ h ih =>
    obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hp).2
    obtain ⟨t,ht,hd⟩ := ih v hh
    exact ⟨t,List.mem_flatMap.mpr ⟨v,hv,ht⟩,hd⟩

-- Partition the eight-edge frontier into groups of four. The coverage equality
-- and all depth-19 searches are computed by the kernel.
private def q28 : q17 := (0,0,0)
private def q29 (i : ℕ) := (((q26 8 q28).drop (4*i)).take 4)
private def q30 (i : ℕ) := (q29 i).all fun t => !(q24 19 t)

private theorem q31 : q30 0 = true := by decide +kernel
private theorem q32 : q30 1 = true := by decide +kernel
private theorem q33 : q30 2 = true := by decide +kernel
private theorem q34 : q30 3 = true := by decide +kernel
private theorem q35 : q30 4 = true := by decide +kernel
private theorem q36 : q30 5 = true := by decide +kernel
private theorem q37 : q30 6 = true := by decide +kernel
private theorem q38 : q30 7 = true := by decide +kernel
private theorem q39 : q30 8 = true := by decide +kernel
private theorem q40 : q30 9 = true := by decide +kernel
private theorem q41 : q30 10 = true := by decide +kernel
private theorem q42 : q30 11 = true := by decide +kernel
private theorem q43 : q30 12 = true := by decide +kernel
private theorem q44 : q30 13 = true := by decide +kernel
private theorem q45 : q30 14 = true := by decide +kernel
private theorem q46 : q30 15 = true := by decide +kernel
private theorem q47 : q30 16 = true := by decide +kernel
private theorem q48 : q30 17 = true := by decide +kernel
private theorem q49 : q30 18 = true := by decide +kernel
private theorem q50 : q30 19 = true := by decide +kernel
private theorem q51 : q30 20 = true := by decide +kernel
private theorem q52 : q30 21 = true := by decide +kernel
private theorem q53 : q30 22 = true := by decide +kernel
private theorem q54 : q30 23 = true := by decide +kernel
private theorem q55 : q30 24 = true := by decide +kernel
private theorem q56 : q30 25 = true := by decide +kernel
private theorem q57 : q30 26 = true := by decide +kernel
private theorem q58 : q30 27 = true := by decide +kernel
private theorem q59 : q30 28 = true := by decide +kernel
private theorem q60 : q24 27 (0,0,0) = false := by
  have cover : q26 8 q28 = (List.range 29).flatMap q29 := by decide +kernel
  have all : (List.range 29).all q30 = true := by
    have hr : List.range 29 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] := by decide
    rw [hr]
    simp only [List.all_cons,List.all_nil,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50,q51,q52,q53,q54,q55,q56,q57,q58,q59,Bool.true_and]
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨t,ht,hd⟩ := q27 8 19 q28 hh
  rw [cover] at ht
  obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp ht
  have ok := List.all_eq_true.mp all i hi
  simpa [hd] using List.all_eq_true.mp ok t hit

end SixSnake

open SixSnake SimpleGraph Finset SnakeInBox symmDiff

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1.H1 := by
  apply csSup_le'
  rintro k ⟨S,hi,a,b,p,hp,rfl,rfl⟩
  by_contra! h
  let f : Frame := ⟨⟨fun x => x ∆ a, fun _ _ => symmDiff_left_inj.mp⟩,fun x y => by
    change ((x ∆ a) ∆ (y ∆ a)).card = _
    rw [← symmDiff_assoc, symmDiff_right_comm x a y, symmDiff_symmDiff_cancel_right]⟩
  have hf := q25 p hp hi (show 27 ≤ p.length by omega) f 0 [] (by
    intro z hz
    have he : z = a := by simpa using hz
    subst z
    change SixSnake.Small 0 (a ∆ a)
    simp [SixSnake.Small]) (by simp)
  change q24 27 (0,code (a ∆ a),0) = true at hf
  simpa [code,q60] using hf
