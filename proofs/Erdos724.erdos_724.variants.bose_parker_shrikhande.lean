import FormalConjectures.ErdosProblems.«724»

open Finset Fin.CommRing Erdos724

private def affSq (m : ℕ) (c : Fin (m + 1)) (hc : IsUnit c) : LatinSquare (m + 1) where
  mat i j := i + c * j
  row_injective _ _ _ h := hc.mul_left_cancel (add_left_cancel h)
  col_injective j a b h := by change a + c * j = b + c * j at h; exact add_right_cancel h

private lemma odd_pair (m : ℕ) (hodd : Odd (m + 1)) : ∃ L M : LatinSquare (m + 1), IsOrthogonal L M := by
  have h2 : IsUnit (2 : Fin (m + 1)) := by exact_mod_cast (ZMod.isUnit_iff_coprime 2 (m + 1)).2 (Nat.coprime_two_left.2 hodd)
  refine ⟨affSq m 1 isUnit_one, affSq m 2 h2, ?_⟩
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  change (i + 1 * j, i + 2 * j) = (i' + 1 * j', i' + 2 * j') at h
  obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
  have hj : j = j' := by linear_combination hb - ha
  subst hj; rw [show i = i' by linear_combination ha]

private def prodSq {a b : ℕ} (L : LatinSquare a) (M : LatinSquare b) : LatinSquare (a * b) where
  mat x y := finProdFinEquiv (L.mat (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1,
    M.mat (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2)
  row_injective _ _ _ h := by
    have h' := Prod.ext_iff.1 (finProdFinEquiv.injective h)
    exact finProdFinEquiv.symm.injective (Prod.ext (L.row_injective _ h'.1) (M.row_injective _ h'.2))
  col_injective _ _ _ h := by
    have h' := Prod.ext_iff.1 (finProdFinEquiv.injective h)
    exact finProdFinEquiv.symm.injective (Prod.ext (L.col_injective _ h'.1) (M.col_injective _ h'.2))

private lemma prod_orth {a b : ℕ} {L L' : LatinSquare a} {M M' : LatinSquare b} (h1 : IsOrthogonal L L') (h2 : IsOrthogonal M M') :
    IsOrthogonal (prodSq L M) (prodSq L' M') := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h; simp only [prodSq, Prod.mk.injEq] at h
  have ha := Prod.ext_iff.1 (finProdFinEquiv.injective h.1); have hb := Prod.ext_iff.1 (finProdFinEquiv.injective h.2)
  have e1 : ((finProdFinEquiv.symm x).1, (finProdFinEquiv.symm y).1) = ((finProdFinEquiv.symm x').1, (finProdFinEquiv.symm y').1) :=
    h1 (Prod.ext ha.1 hb.1)
  have e2 : ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm y).2) = ((finProdFinEquiv.symm x').2, (finProdFinEquiv.symm y').2) :=
    h2 (Prod.ext ha.2 hb.2)
  simp only [Prod.mk.injEq] at e1 e2
  rw [finProdFinEquiv.symm.injective (Prod.ext e1.1 e2.1), finProdFinEquiv.symm.injective (Prod.ext e1.2 e2.2)]

private def L4 : Matrix (Fin 4) (Fin 4) (Fin 4) := !![0,1,2,3; 1,0,3,2; 2,3,0,1; 3,2,1,0]
private def M4 : Matrix (Fin 4) (Fin 4) (Fin 4) := !![0,2,3,1; 1,3,2,0; 2,0,1,3; 3,1,0,2]
private def L8 : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0,1,2,3,4,5,6,7; 1,0,3,2,5,4,7,6; 2,3,0,1,6,7,4,5; 3,2,1,0,7,6,5,4;
     4,5,6,7,0,1,2,3; 5,4,7,6,1,0,3,2; 6,7,4,5,2,3,0,1; 7,6,5,4,3,2,1,0]
private def M8 : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0,2,4,6,3,1,7,5; 1,3,5,7,2,0,6,4; 2,0,6,4,1,3,5,7; 3,1,7,5,0,2,4,6;
     4,6,0,2,7,5,3,1; 5,7,1,3,6,4,2,0; 6,4,2,0,5,7,1,3; 7,5,3,1,4,6,0,2]
private def L14 : Matrix (Fin 14) (Fin 14) (Fin 14) :=
  !![12,4,8,1,6,2,13,0,7,9,11,10,5,3; 11,12,5,9,2,7,3,13,1,8,10,0,6,4; 0,11,12,6,10,3,8,4,13,2,9,1,7,5;
     10,1,11,12,7,0,4,9,5,13,3,2,8,6; 4,0,2,11,12,8,1,5,10,6,13,3,9,7; 13,5,1,3,11,12,9,2,6,0,7,4,10,8;
     8,13,6,2,4,11,12,10,3,7,1,5,0,9; 2,9,13,7,3,5,11,12,0,4,8,6,1,10; 9,3,10,13,8,4,6,11,12,1,5,7,2,0;
     6,10,4,0,13,9,5,7,11,12,2,8,3,1; 3,7,0,5,1,13,10,6,8,11,12,9,4,2; 5,6,7,8,9,10,0,1,2,3,4,11,12,13;
     7,8,9,10,0,1,2,3,4,5,6,12,13,11; 1,2,3,4,5,6,7,8,9,10,0,13,11,12]
private def M14 : Matrix (Fin 14) (Fin 14) (Fin 14) :=
  !![3,12,1,13,8,2,7,9,11,5,4,0,10,6; 5,4,12,2,13,9,3,8,10,11,6,1,0,7; 7,6,5,12,3,13,10,4,9,0,11,2,1,8;
     11,8,7,6,12,4,13,0,5,10,1,3,2,9; 2,11,9,8,7,12,5,13,1,6,0,4,3,10; 1,3,11,10,9,8,12,6,13,2,7,5,4,0;
     8,2,4,11,0,10,9,12,7,13,3,6,5,1; 4,9,3,5,11,1,0,10,12,8,13,7,6,2; 13,5,10,4,6,11,2,1,0,12,9,8,7,3;
     10,13,6,0,5,7,11,3,2,1,12,9,8,4; 12,0,13,7,1,6,8,11,4,3,2,10,9,5; 0,1,2,3,4,5,6,7,8,9,10,11,13,12;
     6,7,8,9,10,0,1,2,3,4,5,12,11,13; 9,10,0,1,2,3,4,5,6,7,8,13,12,11]

private lemma pair4 : ∃ L M : LatinSquare 4, IsOrthogonal L M :=
  ⟨⟨L4, by show ∀ i, Function.Injective fun j => L4 i j; decide +kernel, by show ∀ j, Function.Injective fun i => L4 i j; decide +kernel⟩,
   ⟨M4, by show ∀ i, Function.Injective fun j => M4 i j; decide +kernel, by show ∀ j, Function.Injective fun i => M4 i j; decide +kernel⟩,
   by show Function.Injective fun p : Fin 4 × Fin 4 => (L4 p.1 p.2, M4 p.1 p.2); decide +kernel⟩

private lemma pair8 : ∃ L M : LatinSquare 8, IsOrthogonal L M :=
  ⟨⟨L8, by show ∀ i, Function.Injective fun j => L8 i j; decide +kernel, by show ∀ j, Function.Injective fun i => L8 i j; decide +kernel⟩,
   ⟨M8, by show ∀ i, Function.Injective fun j => M8 i j; decide +kernel, by show ∀ j, Function.Injective fun i => M8 i j; decide +kernel⟩,
   by show Function.Injective fun p : Fin 8 × Fin 8 => (L8 p.1 p.2, M8 p.1 p.2); decide +kernel⟩

private lemma pair10 : ∃ L M : LatinSquare 10, IsOrthogonal L M :=
  ⟨latinSquare10, orthogonalMate10,
   by show Function.Injective fun p : Fin 10 × Fin 10 => (latinSquare10Mat p.1 p.2, orthogonalMate10Mat p.1 p.2); decide +kernel⟩

private lemma pair14 : ∃ L M : LatinSquare 14, IsOrthogonal L M :=
  ⟨⟨L14, by show ∀ i, Function.Injective fun j => L14 i j; decide +kernel, by show ∀ j, Function.Injective fun i => L14 i j; decide +kernel⟩,
   ⟨M14, by show ∀ i, Function.Injective fun j => M14 i j; decide +kernel, by show ∀ j, Function.Injective fun i => M14 i j; decide +kernel⟩,
   by show Function.Injective fun p : Fin 14 × Fin 14 => (L14 p.1 p.2, M14 p.1 p.2); decide +kernel⟩

private lemma pow2_pair : ∀ k ≥ 2, ∃ L M : LatinSquare (2 ^ k), IsOrthogonal L M := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk; rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | h4
    · exact pair4
    · exact pair8
    · obtain ⟨L, M, h⟩ := pair4; obtain ⟨L', M', h'⟩ := ih (k - 2) (by omega) (by omega)
      rw [show 2 ^ k = 4 * 2 ^ (k - 2) by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega]
      exact ⟨_, _, prod_orth h h'⟩

private def IsOA {α : Type*} (k : ℕ) (S : Set (Fin k → α)) : Prop :=
  ∀ a b : Fin k, a ≠ b → Set.BijOn (fun r => (r a, r b)) S Set.univ

private def rowA {T U : Type*} (β : Fin 5 → T) (r : Fin 4 → Fin 3) : Fin 4 → (T × Fin 3) ⊕ U := fun g => Sum.inl (β g.castSucc, r g)
private def rowB {T U : Type*} (β : Fin 5 → T) (k : U) (r : Fin 4 → Option (Fin 3)) : Fin 4 → (T × Fin 3) ⊕ U :=
  fun g => match r g with | none => Sum.inr k | some s => Sum.inl (β g.castSucc, s)
private def rowC {T U : Type*} (r : Fin 4 → U) : Fin 4 → (T × Fin 3) ⊕ U := fun g => Sum.inr (r g)

private lemma rowB_inl {T U : Type*} {β : Fin 5 → T} {k : U} {r : Fin 4 → Option (Fin 3)} {g : Fin 4} {p : T × Fin 3} :
    rowB β k r g = Sum.inl p ↔ ∃ s, r g = some s ∧ p = (β g.castSucc, s) := by unfold rowB; cases r g <;> simp [eq_comm]

private lemma rowB_inr {T U : Type*} {β : Fin 5 → T} {k : U} {r : Fin 4 → Option (Fin 3)} {g : Fin 4} {k' : U} :
    rowB β k r g = Sum.inr k' ↔ r g = none ∧ k = k' := by unfold rowB; cases r g <;> simp

private lemma inj_of {α : Type*} {k : ℕ} {S : Set (Fin k → α)} (h : IsOA k S) {a b : Fin k} (hab : a ≠ b)
    {r r' : Fin k → α} (hr : r ∈ S) (hr' : r' ∈ S) (h1 : r a = r' a) (h2 : r b = r' b) : r = r' :=
  (h a b hab).injOn hr hr' (Prod.ext h1 h2)

private lemma ex_of {α : Type*} {k : ℕ} {S : Set (Fin k → α)} (h : IsOA k S) {a b : Fin k} (hab : a ≠ b) (x y : α) :
    ∃ r ∈ S, r a = x ∧ r b = y := by
  obtain ⟨r, hr, he⟩ := (h a b hab).surjOn (Set.mem_univ (x, y)); exact ⟨r, hr, (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩

private lemma wilson_OA {T U : Type*} {S5 : Set (Fin 5 → T)} {S3 : Set (Fin 4 → Fin 3)}
    {S4 : Set (Fin 4 → Option (Fin 3))} {SU : Set (Fin 4 → U)} {ι : U → T}
    (h5 : IsOA 5 S5) (h3 : IsOA 4 S3) (h4 : IsOA 4 S4) (hnone : (fun _ => none) ∈ S4) (hU : IsOA 4 SU) (hι : Function.Injective ι) :
    IsOA 4 ({x | ∃ β ∈ S5, (∀ k, ι k ≠ β (Fin.last 4)) ∧ ∃ r ∈ S3, x = rowA β r} ∪
      {x | ∃ β ∈ S5, ∃ k, ι k = β (Fin.last 4) ∧ ∃ r ∈ S4, r ≠ (fun _ => none) ∧ x = rowB β k r} ∪
      {x | ∃ r ∈ SU, x = rowC r}) := by
  classical
  intro a b hab
  have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective _ h)
  have ha4 : a.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last a
  have hb4 : b.castSucc ≠ Fin.last 4 := Fin.castSucc_ne_last b
  have allnone : ∀ r ∈ S4, r a = none → r b = none → r = fun _ => none := fun r hr h1 h2 => inj_of h4 hab hr hnone h1 h2
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro x hx y hy hxy; simp only [Prod.mk.injEq] at hxy; obtain ⟨hxa, hxb⟩ := hxy
    rcases hx with (⟨β, hβ, hβι, r, hr, rfl⟩ | ⟨β, hβ, k, hk, r, hr, hrn, rfl⟩) | ⟨r, hr, rfl⟩ <;>
    rcases hy with (⟨γ, hγ, hγι, s, hs, rfl⟩ | ⟨γ, hγ, k', hk', s, hs, hsn, rfl⟩) | ⟨s, hs, rfl⟩
    · simp only [rowA, Sum.inl.injEq, Prod.mk.injEq] at hxa hxb
      rw [inj_of h5 hab' hβ hγ hxa.1 hxb.1, inj_of h3 hab hr hs hxa.2 hxb.2]
    · obtain ⟨_, _, e1⟩ := rowB_inl.1 hxa.symm; obtain ⟨_, _, e2⟩ := rowB_inl.1 hxb.symm
      simp only [rowA, Prod.mk.injEq] at e1 e2; exact (hβι k' (inj_of h5 hab' hβ hγ e1.1 e2.1 ▸ hk')).elim
    · simp [rowA, rowC] at hxa
    · obtain ⟨_, _, e1⟩ := rowB_inl.1 hxa; obtain ⟨_, _, e2⟩ := rowB_inl.1 hxb
      simp only [rowA, Prod.mk.injEq] at e1 e2; exact (hγι k (inj_of h5 hab' hβ hγ e1.1.symm e2.1.symm ▸ hk)).elim
    · cases hra : r a with
      | none =>
        cases hrb : r b with
        | none => exact absurd (allnone r hr hra hrb) hrn
        | some v =>
          have xa : rowB β k r a = Sum.inr k := by simp [rowB, hra]
          have xb : rowB β k r b = Sum.inl (β b.castSucc, v) := by simp [rowB, hrb]
          rw [xa] at hxa; rw [xb] at hxb
          obtain ⟨hsa, rfl⟩ := rowB_inr.1 hxa.symm; obtain ⟨_, hsb, e⟩ := rowB_inl.1 hxb.symm; simp only [Prod.mk.injEq] at e
          obtain rfl : β = γ := inj_of h5 hb4 hβ hγ e.1 (hk.symm.trans hk')
          rw [inj_of h4 hab hr hs (hra.trans hsa.symm) (hrb.trans (by rw [hsb, e.2]))]
      | some v =>
        have xa : rowB β k r a = Sum.inl (β a.castSucc, v) := by simp [rowB, hra]
        rw [xa] at hxa
        obtain ⟨_, hsa, e⟩ := rowB_inl.1 hxa.symm; simp only [Prod.mk.injEq] at e
        cases hrb : r b with
        | none =>
          have xb : rowB β k r b = Sum.inr k := by simp [rowB, hrb]
          rw [xb] at hxb
          obtain ⟨hsb, rfl⟩ := rowB_inr.1 hxb.symm
          obtain rfl : β = γ := inj_of h5 ha4 hβ hγ e.1 (hk.symm.trans hk')
          rw [inj_of h4 hab hr hs (hra.trans (by rw [hsa, e.2])) (hrb.trans hsb.symm)]
        | some v' =>
          have xb : rowB β k r b = Sum.inl (β b.castSucc, v') := by simp [rowB, hrb]
          rw [xb] at hxb
          obtain ⟨_, hsb, e'⟩ := rowB_inl.1 hxb.symm; simp only [Prod.mk.injEq] at e'
          obtain rfl : β = γ := inj_of h5 hab' hβ hγ e.1 e'.1
          obtain rfl : k = k' := hι (hk.trans hk'.symm)
          rw [inj_of h4 hab hr hs (hra.trans (by rw [hsa, e.2])) (hrb.trans (by rw [hsb, e'.2]))]
    · exact (hrn (allnone r hr (rowB_inr.1 hxa).1 (rowB_inr.1 hxb).1)).elim
    · simp [rowA, rowC] at hxa
    · exact (hsn (allnone s hs (rowB_inr.1 hxa.symm).1 (rowB_inr.1 hxb.symm).1)).elim
    · simp only [rowC, Sum.inr.injEq] at hxa hxb; rw [inj_of hU hab hr hs hxa hxb]
  · rintro ⟨⟨p, α⟩ | k, ⟨q, α'⟩ | k'⟩ -
    · obtain ⟨β, hβ, e1, e2⟩ := ex_of h5 hab' p q
      by_cases hι' : ∃ k, ι k = β (Fin.last 4)
      · obtain ⟨k, hk⟩ := hι'; obtain ⟨r, hr, r1, r2⟩ := ex_of h4 hab (some α) (some α')
        exact ⟨rowB β k r, Or.inl (Or.inr ⟨β, hβ, k, hk, r, hr, fun h => by simp [h] at r1, rfl⟩), by simp [rowB, r1, r2, e1, e2]⟩
      · push_neg at hι'; obtain ⟨r, hr, r1, r2⟩ := ex_of h3 hab α α'
        exact ⟨rowA β r, Or.inl (Or.inl ⟨β, hβ, hι', r, hr, rfl⟩), by simp [rowA, r1, r2, e1, e2]⟩
    · obtain ⟨β, hβ, e1, e2⟩ := ex_of h5 ha4 p (ι k'); obtain ⟨r, hr, r1, r2⟩ := ex_of h4 hab (some α) none
      exact ⟨rowB β k' r, Or.inl (Or.inr ⟨β, hβ, k', e2.symm, r, hr, fun h => by simp [h] at r1, rfl⟩), by simp [rowB, r1, r2, e1]⟩
    · obtain ⟨β, hβ, e1, e2⟩ := ex_of h5 hb4 q (ι k); obtain ⟨r, hr, r1, r2⟩ := ex_of h4 hab none (some α')
      exact ⟨rowB β k r, Or.inl (Or.inr ⟨β, hβ, k, e2.symm, r, hr, fun h => by simp [h] at r2, rfl⟩), by simp [rowB, r1, r2, e1]⟩
    · obtain ⟨r, hr, r1, r2⟩ := ex_of hU hab k k'
      exact ⟨rowC r, Or.inr ⟨r, hr, rfl⟩, by simp [rowC, r1, r2]⟩

private lemma pair_of_OA {α : Type*} [Fintype α] {n : ℕ} (e : α ≃ Fin n) {S : Set (Fin 4 → α)} (h : IsOA 4 S) :
    ∃ L M : LatinSquare n, IsOrthogonal L M := by
  classical
  let row (i j : Fin n) := (ex_of h (by decide : (0 : Fin 4) ≠ 1) (e.symm i) (e.symm j)).choose
  have hr (i j : Fin n) := (ex_of h (by decide : (0 : Fin 4) ≠ 1) (e.symm i) (e.symm j)).choose_spec
  have key (a b : Fin 4) (hab : a ≠ b) (i j i' j' : Fin n) (ha : row i j a = row i' j' a) (hb : row i j b = row i' j' b) : i = i' ∧ j = j' := by
    have := inj_of h hab (hr i j).1 (hr i' j').1 ha hb
    exact ⟨e.symm.injective ((hr i j).2.1 ▸ (hr i' j').2.1 ▸ congrFun this 0),
           e.symm.injective ((hr i j).2.2 ▸ (hr i' j').2.2 ▸ congrFun this 1)⟩
  refine ⟨⟨fun i j => e (row i j 2),
      fun i j j' hj => (key 0 2 (by decide) i j i j' ((hr i j).2.1.trans (hr i j').2.1.symm) (e.injective hj)).2,
      fun j i i' hi => (key 1 2 (by decide) i j i' j ((hr i j).2.2.trans (hr i' j).2.2.symm) (e.injective hi)).1⟩,
    ⟨fun i j => e (row i j 3),
      fun i j j' hj => (key 0 3 (by decide) i j i j' ((hr i j).2.1.trans (hr i j').2.1.symm) (e.injective hj)).2,
      fun j i i' hi => (key 1 3 (by decide) i j i' j ((hr i j).2.2.trans (hr i' j).2.2.symm) (e.injective hi)).1⟩,
    fun ⟨i, j⟩ ⟨i', j'⟩ hp => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp; obtain ⟨hi, hj⟩ := key 2 3 (by decide) i j i' j' (e.injective h1) (e.injective h2); rw [hi, hj]⟩

private lemma oa_range {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} (f : ι → Fin k → α)
    (hcard : Fintype.card ι = Fintype.card α * Fintype.card α) (h : ∀ a b : Fin k, a ≠ b → Function.Injective fun i => (f i a, f i b)) :
    IsOA k (Set.range f) := fun a b hab =>
  ⟨fun _ _ => Set.mem_univ _, by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; rw [h a b hab hij], fun xy _ => by
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨h a b hab, by rw [hcard, Fintype.card_prod]⟩).2 xy
    exact ⟨f i, ⟨i, rfl⟩, hi⟩⟩

private lemma cyc_OA {t k : ℕ} [NeZero t] (c : Fin k → ZMod t × ZMod t)
    (hc : ∀ a b, a ≠ b → IsUnit ((c a).1 * (c b).2 - (c a).2 * (c b).1)) :
    IsOA k (Set.range fun ij : ZMod t × ZMod t => fun a => (c a).1 * ij.1 + (c a).2 * ij.2) :=
  oa_range _ (by simp [Fintype.card_prod]) fun a b hab ⟨i, j⟩ ⟨i', j'⟩ h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h; have hd := hc a b hab
    rw [sub_eq_zero.1 (hd.mul_right_eq_zero.1 (by linear_combination (c b).2 * h1 - (c a).2 * h2 : _ * (i - i') = 0)),
        sub_eq_zero.1 (hd.mul_right_eq_zero.1 (by linear_combination (c a).1 * h2 - (c b).1 * h1 : _ * (j - j') = 0))]

private def T4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0,0,3,0],![0,1,1,3],![0,2,2,2],![0,3,0,1]], ![![1,0,1,1],![1,1,3,2],![1,2,0,3],![1,3,2,0]],
    ![![2,0,2,3],![2,1,0,0],![2,2,3,1],![2,3,1,2]], ![![3,0,0,2],![3,1,2,1],![3,2,1,0],![3,3,3,3]]]
private def f4 (p : Fin 4 × Fin 4) : Fin 4 → Option (Fin 3) := fun g => if h : (T4 p.1 p.2 g).1 < 3 then some ⟨_, h⟩ else none

private lemma pair_3t_u {t u : ℕ} (ht : Nat.Coprime 6 t) (hu : Odd u) (hut : u ≤ t) :
    ∃ L M : LatinSquare (3 * t + u), IsOrthogonal L M := by
  have : NeZero u := ⟨by rintro rfl; simp at hu⟩; have : NeZero t := ⟨by rintro rfl; simp at ht⟩
  have h2t : IsUnit (2 : ZMod t) := by exact_mod_cast (ZMod.isUnit_iff_coprime 2 t).2 (ht.coprime_dvd_left (by norm_num : 2 ∣ 6))
  have h3t : IsUnit (3 : ZMod t) := by exact_mod_cast (ZMod.isUnit_iff_coprime 3 t).2 (ht.coprime_dvd_left (by norm_num : 3 ∣ 6))
  have h2u : IsUnit (2 : ZMod u) := by exact_mod_cast (ZMod.isUnit_iff_coprime 2 u).2 (Nat.coprime_two_left.2 hu)
  have h23 : IsUnit (2 : ZMod 3) := by exact_mod_cast (ZMod.isUnit_iff_coprime 2 3).2 (by norm_num)
  let c5 {m : ℕ} : Fin 5 → ZMod m × ZMod m := ![(1, 0), (0, 1), (1, 1), (1, 2), (1, 3)]
  let c4 {m : ℕ} : Fin 4 → ZMod m × ZMod m := ![(1, 0), (0, 1), (1, 1), (1, 2)]
  have hW := wilson_OA (T := ZMod t) (U := ZMod u)
    (cyc_OA (t := t) c5 fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [c5] <;> norm_num <;>
      first | exact h2t | exact h3t | exact h2t.neg | exact h3t.neg | exact isUnit_one.neg | skip)
    (cyc_OA (t := 3) c4 fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [c4] <;> norm_num <;>
      first | exact h23 | exact h23.neg | exact isUnit_one.neg | skip)
    (oa_range f4 (by simp) (by decide +kernel)) ⟨(3, 3), by decide +kernel⟩
    (cyc_OA (t := u) c4 fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [c4] <;> norm_num <;>
      first | exact h2u | exact h2u.neg | exact isUnit_one.neg | skip)
    (fun k k' h => ZMod.val_injective u (by
      rw [← ZMod.val_cast_of_lt (n := t) ((ZMod.val_lt k).trans_le hut),
          ← ZMod.val_cast_of_lt (n := t) ((ZMod.val_lt k').trans_le hut)]; exact congrArg ZMod.val h))
  exact pair_of_OA (Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod, ZMod.card]; ring)) hW

theorem OMA.solution : type_of% @Erdos724.erdos_724.variants.bose_parker_shrikhande := by
  classical
  intro n hn
  suffices hp : ∃ L M : LatinSquare n, IsOrthogonal L M by
    obtain ⟨L, M, h⟩ := hp
    have hne : L ≠ M := fun heq => by
      obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 (L.row_injective ⟨1, by omega⟩)) (L.mat ⟨0, by omega⟩ ⟨0, by omega⟩)
      have e : ((⟨1, by omega⟩ : Fin n), j) = (⟨0, by omega⟩, ⟨0, by omega⟩) := (heq ▸ h : IsOrthogonal L L) (by simp only [hj])
      have := congrArg (fun p => p.1.1) e; simp at this
    refine le_csSup ⟨Fintype.card (LatinSquare n), by rintro _ ⟨S, rfl, -⟩; exact card_le_univ S⟩
      ⟨{L, M}, card_pair hne, fun A hA B hB hAB => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact h
    · exact fun p q hpq => h (Prod.ext (Prod.ext_iff.1 hpq).2 (Prod.ext_iff.1 hpq).1)
    · exact absurd rfl hAB
  rcases Nat.even_or_odd n with he | ho
  · rcases (show n % 4 = 0 ∨ n % 4 = 2 by obtain ⟨r, rfl⟩ := he; omega) with h0 | h2
    · obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
      have hk : 2 ≤ k := by by_contra hk; obtain ⟨r, rfl⟩ := hm; interval_cases k <;> omega
      obtain ⟨L, M, h⟩ := pow2_pair k hk
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by obtain ⟨r, rfl⟩ := hm; omega⟩
      obtain ⟨L', M', h'⟩ := odd_pair m' hm; exact ⟨prodSq L L', prodSq M M', prod_orth h h'⟩
    · by_cases h10 : n = 10; · subst h10; exact pair10
      by_cases h14 : n = 14; · subst h14; exact pair14
      by_cases h30 : n = 30
      · subst h30; obtain ⟨L, M, h⟩ := odd_pair 2 (by decide); obtain ⟨L', M', h'⟩ := pair10; exact ⟨prodSq L L', prodSq M M', prod_orth h h'⟩
      obtain ⟨t, u, ht2, ht3, hu, hut, rfl⟩ : ∃ t u, t % 2 = 1 ∧ t % 3 ≠ 0 ∧ u % 2 = 1 ∧ u ≤ t ∧ n = 3 * t + u := by
        rcases (show n % 24 = 2 ∨ n % 24 = 22 ∨ (n % 24 = 6 ∨ n % 24 = 10 ∨ n % 24 = 14 ∨ n % 24 = 18) by omega) with hr | hr | hr
        · exact ⟨6 * (n / 24) + 1, n - 3 * (6 * (n / 24) + 1), by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨6 * (n / 24) + 7, n - 3 * (6 * (n / 24) + 7), by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨6 * (n / 24) + 5, n - 3 * (6 * (n / 24) + 5), by omega, by omega, by omega, by omega, by omega⟩
      exact pair_3t_u (by rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_left]; exact ⟨Nat.coprime_two_left.2 (Nat.odd_iff.2 ht2), (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)⟩) (Nat.odd_iff.2 hu) hut
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact odd_pair m ho
