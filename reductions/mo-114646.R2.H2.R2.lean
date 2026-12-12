import OMAReductions.R_mo_114646_R2

/-!
## A flip reduction of the intersecting triangulation problem

The partial triangulations which hit a maximal family meet one another:
otherwise complete the first while flipping out every chord of the
second. This leaves an intersecting antichain of minimal generators.
It is self-blocking among feasible partial triangulations and each of
its chords has a private witness. The same completion argument works
even when the two original partial triangulations cross one another.

For a transversal pair, a disjoint matching of one exclusive star
into the other suffices. One-step rotations give this matching for
successive translates. The two open inputs below ask separately for
the other star matchings and the upper-shadow bound for the remaining
self-blocking antichains. Neither requires a stability version of Kalai.
-/


-- Reduction mo-114646.R2.H2.R2 of step mo-114646.R2.H2
-- Credit: @vovakirdan

namespace OMA.R_mo_114646_R2_H2_R2

open OMA.S_mo_114646 Finset
open scoped Classical

/-- For distinct chords other than successive translates, match one
exclusive star injectively into the other, pairing disjoint triangulations.
There is no intersection condition on the input to the matching. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ x y : ℕ × ℕ, IsDiagonal n x → IsDiagonal n y → x ≠ y →
    (let r := fun d : ℕ × ℕ =>
       if d.1 < d.2 ∧ d.2 < n then
         if d.2 + 1 = n then (0,d.1+1) else (d.1+1,d.2+1)
       else d
     r x ≠ y ∧ r y ≠ x) →
    ∃ d ∈ ({x,y} : Finset (ℕ × ℕ)), ∀ B : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ B, IsTriangulation n T ∧ (x ∈ T ∨ y ∈ T) ∧ d ∉ T) →
      ∃ f : Finset (ℕ × ℕ) → Finset (ℕ × ℕ), Set.InjOn f (B : Set _) ∧
        ∀ T ∈ B, IsTriangulation n (f T) ∧ d ∈ f T ∧ Disjoint T (f T)

/-- Bound the triangulation shadow of an intersecting antichain with
no one- or two-chord generators. Each generator is minimal already
against the other generators, and every feasible transversal contains
one of them. Even a crossing pair of chords fails to hit all generators. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ A : Finset (Finset (ℕ × ℕ)),
    (∀ P ∈ A, 3 ≤ P.card ∧ ∃ T, IsTriangulation n T ∧ P ⊆ T) →
    (∀ P ∈ A, ∀ Q ∈ A, P ⊆ Q → P = Q) →
    (∀ P ∈ A, ∀ Q ∈ A, (P ∩ Q).Nonempty) →
    (∀ P ∈ A, ∀ x ∈ P, ∃ Q ∈ A, P ∩ Q = {x}) →
    (∀ T, IsTriangulation n T → ∀ B ⊆ T,
      (∀ P ∈ A, (B ∩ P).Nonempty) → ∃ P ∈ A, P ⊆ B) →
    (∀ x y, IsDiagonal n x → IsDiagonal n y → ∃ P ∈ A, x ∉ P ∧ y ∉ P) →
    ∀ S : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ S, IsTriangulation n T ∧ ∃ P ∈ A, P ⊆ T) →
      S.card ≤ catalan (n-3)

lemma cross_rev {d e : ℕ × ℕ} (h : Cross d e) : Cross e d :=
  h.symm

/-- A replacement crossing just the specified chord. On either side
of ac, take the last neighbor of a before c and the first one after c,
including the two boundary neighbors as options. -/
lemma replacement {n a c : ℕ} {T : Finset (ℕ × ℕ)} (tri : IsTriangulation n T)
    (ac : (a,c) ∈ T) :
    ∃ r : ℕ × ℕ, IsDiagonal n r ∧ Cross (a,c) r ∧
      ∀ e ∈ T, e ≠ (a,c) → ¬Cross e r := by
  have diag := tri.2.1 _ ac
  simp only [IsDiagonal] at diag
  let L := insert (a+1) ((range c).filter fun z => (a,z) ∈ T)
  let b := L.max' (insert_nonempty _ _)
  have low : a+1 ≤ b := le_max' L _ (mem_insert_self _ _)
  have hb : b = a+1 ∨ (b < c ∧ (a,b) ∈ T) := by
    have mem : b ∈ L := max'_mem L _
    simpa only [L,mem_insert,mem_filter,mem_range] using mem
  have bc : b < c := by omega
  have prev (z) (hz : z < c) (h : (a,z) ∈ T) : z ≤ b :=
    le_max' L _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hz,h⟩)))
  have split (u v) (he : (u,v) ∈ T) : ¬ Cross (u,v) (a,b) := by
    rcases hb with hh|⟨_,hh⟩
    · simp only [Cross]; omega
    exact tri.2.2 _ he _ hh
  let H := (range n).filter fun z => c < z ∧ ((a,z) ∈ T ∨ (a = 0 ∧ z = n-1))
  by_cases hh : H.Nonempty
  · let d := H.min' hh
    obtain ⟨dn,dc,ad⟩ := mem_filter.mp (show d ∈ H from min'_mem H hh)
    have dn' := mem_range.mp dn
    refine ⟨(b,d),by simp only [IsDiagonal]; omega,by simp only [Cross]; omega,?_⟩
    rintro ⟨u,v⟩ he ne cr
    have hvc := tri.2.1 _ he
    have sb := split u v he
    have sd : ¬ Cross (u,v) (a,d) := by
      rcases ad with hd|⟨ha,hd⟩
      · exact tri.2.2 _ he _ hd
      simp only [IsDiagonal,Cross] at hvc ⊢
      omega
    simp only [IsDiagonal, Cross] at hvc sb sd cr
    have ua : u = a := by omega
    subst u
    by_cases h : v < c
    · have := prev v h he; omega
    by_cases eq : v = c
    · exact ne (by rw [eq])
    have vd : d ≤ v := min'_le H _ (mem_filter.mpr
      ⟨mem_range.mpr hvc.2.1,by omega,Or.inl he⟩)
    omega
  · have az : 0 < a := by
      by_contra! h
      exact hh ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,Or.inr ⟨by omega,rfl⟩⟩⟩
    let K := insert (a-1) ((range a).filter fun z => (z,a) ∈ T)
    let d := K.min' (insert_nonempty _ _)
    have hd : d = a-1 ∨ (d < a ∧ (d,a) ∈ T) := by
      have mem : d ∈ K := min'_mem K _
      simpa only [K,mem_insert,mem_filter,mem_range] using mem
    have da : d < a := by omega
    refine ⟨(d,b),by simp only [IsDiagonal]; omega,by simp only [Cross]; omega,?_⟩
    rintro ⟨u,v⟩ he ne cr
    have hvc := tri.2.1 _ he
    have sb := split u v he
    have sd : ¬ Cross (u,v) (d,a) := by
      rcases hd with h|⟨_,h⟩
      · simp only [Cross]; omega
      exact tri.2.2 _ he _ h
    simp only [IsDiagonal,Cross] at hvc sb sd cr
    by_cases h : v = a
    · subst v
      have du : d ≤ u := min'_le K _ (mem_insert.mpr
        (Or.inr (mem_filter.mpr ⟨mem_range.mpr hvc.1,he⟩)))
      omega
    have ua : u = a := by omega
    subst u
    by_cases h : v < c
    · have := prev v h he; omega
    by_cases eq : v = c
    · exact ne (by rw [eq])
    exact hh ⟨v,mem_filter.mpr ⟨mem_range.mpr hvc.2.1,by omega,Or.inl he⟩⟩

lemma flip {n : ℕ} {T : Finset (ℕ × ℕ)} (tri : IsTriangulation n T)
    {d : ℕ × ℕ} (hd : d ∈ T) :
    ∃ r : ℕ × ℕ, Cross d r ∧ IsTriangulation n (insert r (T.erase d)) := by
  obtain ⟨a,c⟩ := d
  obtain ⟨r,dr,cr,keep⟩ := replacement tri hd
  have fresh : r ∉ T := fun h => tri.2.2 _ hd _ h cr
  refine ⟨r,cr,?_,?_,?_⟩
  · rw [card_insert_of_notMem (fun hr => fresh (mem_of_mem_erase hr)),card_erase_add_one hd]
    exact tri.1
  · intro e he
    rcases mem_insert.mp he with h|h
    · exact h.symm ▸ dr
    exact tri.2.1 e (mem_of_mem_erase h)
  · intro e he f hf
    rcases mem_insert.mp he with h|h <;> rcases mem_insert.mp hf with k|k
    · rw [h,k]; unfold Cross; omega
    · rw [h]
      exact fun hcr => keep _ (mem_of_mem_erase k) (mem_erase.mp k).1 (cross_rev hcr)
    · rw [k]; exact keep _ (mem_of_mem_erase h) (mem_erase.mp h).1
    exact tri.2.2 _ (mem_of_mem_erase h) _ (mem_of_mem_erase k)

/-- Any partial triangulation disjoint from a second partial triangulation
has a completion avoiding the second one. Flip common chords one by one. -/
theorem avoid {n : ℕ} (P Q : Finset (ℕ × ℕ)) (dis : Disjoint P Q)
    (nc : ∀ d ∈ Q, ∀ e ∈ Q, ¬ Cross d e)
    (T : Finset (ℕ × ℕ)) (tri : IsTriangulation n T) (sub : P ⊆ T) :
    ∃ U, IsTriangulation n U ∧ P ⊆ U ∧ Disjoint U Q := by
  suffices go : ∀ k : ℕ, ∀ V, IsTriangulation n V → P ⊆ V → (V ∩ Q).card = k →
      ∃ U, IsTriangulation n U ∧ P ⊆ U ∧ Disjoint U Q from go _ T tri sub rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V hV sv hk
    by_cases empty : Disjoint V Q
    · exact ⟨V,hV,sv,empty⟩
    obtain ⟨d,hv,hq⟩ := not_disjoint_iff.mp empty
    obtain ⟨r,cr,hr⟩ := flip hV hv
    have rq : r ∉ Q := fun h => nc d hq r h cr
    let W := insert r (V.erase d)
    have sw : P ⊆ W :=
      (subset_erase.mpr ⟨sv,fun h => disjoint_left.mp dis h hq⟩).trans (subset_insert _ _)
    have inc : W ∩ Q ⊆ (V ∩ Q).erase d := by
      intro x hx
      obtain ⟨h,hq'⟩ := mem_inter.mp hx
      have xm := (mem_insert.mp h).resolve_left (fun e => rq (e ▸ hq'))
      exact mem_erase.mpr ⟨(mem_erase.mp xm).1,mem_inter.mpr ⟨mem_of_mem_erase xm,hq'⟩⟩
    have lt := lt_of_le_of_lt (card_le_card inc)
      (card_lt_card (erase_ssubset (mem_inter.mpr ⟨hv,hq⟩)))
    exact ih _ (lt.trans_eq hk) W hr sw rfl

/-- Feasible transversals of a maximal intersecting family intersect
one another, even though arbitrary transversals need not. -/
theorem partial_meet {n : ℕ} {S : Finset (Finset (ℕ × ℕ))}
    (maxi : ∀ T, IsTriangulation n T → (∀ U ∈ S, (T ∩ U).Nonempty) → T ∈ S)
    {P Q T U : Finset (ℕ × ℕ)} (ht : IsTriangulation n T) (hu : IsTriangulation n U)
    (pt : P ⊆ T) (qu : Q ⊆ U)
    (hp : ∀ W ∈ S, (P ∩ W).Nonempty) (hq : ∀ W ∈ S, (Q ∩ W).Nonempty) :
    (P ∩ Q).Nonempty := by
  by_contra no
  have dis : Disjoint P Q := disjoint_left.mpr fun _ h h' => no ⟨_,mem_inter.mpr ⟨h,h'⟩⟩
  obtain ⟨V,hv,pv,vd⟩ := avoid P Q dis (fun d hd e he => hu.2.2 d (qu hd) e (qu he)) T ht pt
  have vs := maxi V hv (fun W hw => (hp W hw).mono (inter_subset_inter pv Subset.rfl))
  obtain ⟨x,hx⟩ := hq V vs
  exact disjoint_left.mp vd (mem_inter.mp hx).2 (mem_inter.mp hx).1

/-- Extract the canonical minimal feasible transversals, including
the private intersection witness for each generator element. -/
lemma large_generators (large : H2) {n : ℕ} (hn : 6 ≤ n)
    (S : Finset (Finset (ℕ × ℕ))) (hne : S.Nonempty)
    (tri : ∀ T ∈ S, IsTriangulation n T)
    (hit : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    (maxi : ∀ T, IsTriangulation n T → (∀ U ∈ S, (T ∩ U).Nonempty) → T ∈ S)
    (no : ∀ x y, IsDiagonal n x → IsDiagonal n y → ∃ T ∈ S, x ∉ T ∧ y ∉ T) :
    S.card ≤ catalan (n-3) := by
  let meets (P : Finset (ℕ × ℕ)) := ∀ U ∈ S, (P ∩ U).Nonempty
  let A := (S.biUnion powerset).filter (fun P => meets P ∧ ∀ x ∈ P, ¬meets (P.erase x))
  have inA (P) (hp : P ∈ A) : meets P ∧ ∀ x ∈ P, ¬meets (P.erase x) := (mem_filter.mp hp).2
  have feasible (P) (hp : P ∈ A) : ∃ T, IsTriangulation n T ∧ P ⊆ T := by
    obtain ⟨T,ht,hp⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    exact ⟨T,tri T ht,mem_powerset.mp hp⟩
  have extract (T) (ht : T ∈ S) (B : Finset (ℕ × ℕ)) (sub : B ⊆ T) (good : meets B) :
      ∃ P ∈ A, P ⊆ B := by
    let W := B.powerset.filter meets
    have ne : W.Nonempty := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,good⟩⟩
    obtain ⟨P,hP,hmin⟩ := W.exists_min_image Finset.card ne
    obtain ⟨pb,hp⟩ := mem_filter.mp hP
    have below := mem_powerset.mp pb
    refine ⟨P,mem_filter.mpr ⟨mem_biUnion.mpr ⟨T,ht,mem_powerset.mpr (below.trans sub)⟩,hp,?_⟩,below⟩
    intro x hx smaller
    exact (card_lt_card (erase_ssubset hx)).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x P).trans below),smaller⟩))
  have generate (T) (ht : T ∈ S) : ∃ P ∈ A, P ⊆ T := extract T ht T Subset.rfl (hit T ht)
  have both (P) (hp : P ∈ A) (Q) (hq : Q ∈ A) : (P ∩ Q).Nonempty := by
    obtain ⟨T,ht,pt⟩ := feasible P hp
    obtain ⟨U,hu,qu⟩ := feasible Q hq
    exact partial_meet maxi ht hu pt qu (inA P hp).1 (inA Q hq).1
  apply large n hn A _ _ both _ _ _ S (fun T ht => ⟨tri T ht,generate T ht⟩)
  · intro P hp
    obtain ⟨T,ht,pt⟩ := feasible P hp
    refine ⟨?_,T,ht,pt⟩
    obtain ⟨U,hu⟩ := hne
    obtain ⟨x,hx⟩ := (inA P hp).1 U hu
    have xp := (mem_inter.mp hx).1
    have xd := ht.2.1 x (pt xp)
    by_contra! hsmall
    have poss : ∃ y ∈ P, ∀ z ∈ P, z = x ∨ z = y := by
      by_cases h : (P.erase x).Nonempty
      · obtain ⟨y,hy⟩ := h
        have h1 := card_erase_add_one xp
        refine ⟨y,mem_of_mem_erase hy,fun z hz => ?_⟩
        by_cases eq : z = x
        · exact Or.inl eq
        exact Or.inr (card_le_one.mp (by omega : (P.erase x).card ≤ 1) _ (mem_erase.mpr ⟨eq,hz⟩) _ hy)
      exact ⟨x,xp,fun z hz => Or.inl (by by_contra e; exact h ⟨z,mem_erase.mpr ⟨e,hz⟩⟩)⟩
    obtain ⟨y,yp,all⟩ := poss
    obtain ⟨V,hv,hxv,hyv⟩ := no x y xd (ht.2.1 y (pt yp))
    obtain ⟨z,hz⟩ := (inA P hp).1 V hv
    obtain ⟨zp,zv⟩ := mem_inter.mp hz
    rcases all z zp with rfl|rfl <;> contradiction
  · intro P hp Q hq sub
    apply Subset.antisymm sub
    intro x hx
    by_contra miss
    exact (inA Q hq).2 x hx (fun U hu =>
      ((inA P hp).1 U hu).mono (inter_subset_inter (subset_erase.mpr ⟨sub,miss⟩) Subset.rfl))
  · intro P hp x hx
    have old := (inA P hp).2 x hx
    unfold meets at old
    push Not at old
    obtain ⟨U,hu,avoidU⟩ := old
    obtain ⟨Q,hq,qu⟩ := generate U hu
    have eq (z) (hz : z ∈ P ∩ Q) : z = x := by
      by_contra ne
      exact (not_nonempty_iff_eq_empty.mpr avoidU) ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,(mem_inter.mp hz).1⟩,qu (mem_inter.mp hz).2⟩⟩
    obtain ⟨z,hz⟩ := both P hp Q hq
    exact ⟨Q,hq,eq_singleton_iff_unique_mem.mpr ⟨eq z hz ▸ hz,eq⟩⟩
  · intro T ht B bt good
    have hb : meets B := by
      intro U hu
      obtain ⟨P,hp,pu⟩ := generate U hu
      exact (good P hp).mono (inter_subset_inter Subset.rfl pu)
    exact extract T (maxi T ht (fun U hu => (hb U hu).mono (inter_subset_inter bt Subset.rfl))) B bt hb
  · intro x y hx hy
    obtain ⟨T,ht,mx,my⟩ := no x y hx hy
    obtain ⟨P,hp,pt⟩ := generate T ht
    exact ⟨P,hp,fun h => mx (pt h),fun h => my (pt h)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-114646.R2.H1.lean (via LTS Wiki)
private lemma isDiagonal_false_of_le_three {n : ℕ} (hn : n ≤ 3) {d : ℕ × ℕ}
    (hd : IsDiagonal n d) : False := by
  rcases hd with ⟨h1, h2, h3, h4⟩
  omega

private lemma noncrossing_card_le (n : ℕ) :
    ∀ U : Finset (ℕ × ℕ), (∀ d ∈ U, IsDiagonal n d) →
      (∀ d ∈ U, ∀ e ∈ U, ¬ Cross d e) → U.card ≤ n - 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hU hnc
    by_cases hn : n ≤ 3
    · have hU0 : U = ∅ := by
        ext d
        simp only [notMem_empty, iff_false]
        intro hd
        exact isDiagonal_false_of_le_three hn (hU d hd)
      simp [hU0]
    by_cases hne : U.Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := hne
      have hdab := hU (a, b) hab
      rcases hdab with ⟨hab1, hab2, hab3, hab4⟩
      dsimp only at hab1 hab2 hab3 hab4
      let U' := U.erase (a, b)
      let U1 := U'.filter (fun d => a ≤ d.1 ∧ d.2 ≤ b)
      let U2 := U'.filter (fun d => ¬ (a ≤ d.1 ∧ d.2 ≤ b))
      have hcard : U.card = 1 + U1.card + U2.card := by
        have h1 : U'.card + 1 = U.card := card_erase_add_one hab
        have h2 : U1.card + U2.card = U'.card := card_filter_add_card_filter_not _
        omega
      -- Inner polygon of size n1 = b - a + 1
      let n1 := b - a + 1
      have hn1_lt : n1 < n := by dsimp [n1]; omega
      let f1 : ℕ × ℕ → ℕ × ℕ := fun d => (d.1 - a, d.2 - a)
      have hf1_inj : Set.InjOn f1 (U1 : Set (ℕ × ℕ)) := by
        intro d hd e he hfe
        have hd' := (mem_filter.mp hd).2
        have he' := (mem_filter.mp he).2
        have h1 : d.1 - a = e.1 - a := congrArg Prod.fst hfe
        have h2 : d.2 - a = e.2 - a := congrArg Prod.snd hfe
        have hd12 := (hU d (mem_of_mem_erase (mem_filter.mp hd).1)).1
        have he12 := (hU e (mem_of_mem_erase (mem_filter.mp he).1)).1
        exact Prod.ext (by omega) (by omega)
      have hU1_card : U1.card ≤ n1 - 3 := by
        rw [← card_image_of_injOn hf1_inj]
        apply ih n1 hn1_lt
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hmem := mem_filter.mp hd
          have hne_ab : d ≠ (a, b) := (mem_erase.mp hmem.1).1
          have hdd := hU d (mem_of_mem_erase hmem.1)
          rcases hdd with ⟨h1, h2, h3, h4⟩
          rcases hmem.2 with ⟨ha1, hb2⟩
          dsimp only [f1, n1]
          refine ⟨by omega, by omega, by omega, ?_⟩
          rintro ⟨hz, hm⟩
          apply hne_ab
          exact Prod.ext (by omega) (by omega)
        · intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hd' := (mem_filter.mp hd).2
          have he' := (mem_filter.mp he).2
          have hd12 := (hU d (mem_of_mem_erase (mem_filter.mp hd).1)).1
          have he12 := (hU e (mem_of_mem_erase (mem_filter.mp he).1)).1
          apply hnc d (mem_of_mem_erase (mem_filter.mp hd).1)
            e (mem_of_mem_erase (mem_filter.mp he).1)
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · dsimp only [f1] at c1 c2 c3; exact Or.inl ⟨by omega, by omega, by omega⟩
          · dsimp only [f1] at c1 c2 c3; exact Or.inr ⟨by omega, by omega, by omega⟩
      -- Outer polygon of size n2 = n - (b - a - 1)
      let shift := b - a - 1
      let n2 := n - shift
      have hn2_lt : n2 < n := by dsimp [n2, shift]; omega
      let g : ℕ → ℕ := fun x => if x ≤ a then x else x - shift
      let f2 : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      have hU2_ext : ∀ d ∈ U2, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        intro d hd
        have hmem := mem_filter.mp hd
        have hdU := mem_of_mem_erase hmem.1
        have hdd := hU d hdU
        have hnot := hmem.2
        have hnc1 := hnc (a, b) hab d hdU
        unfold Cross at hnc1
        dsimp only at hnc1
        constructor <;> omega
      have hg_mono : ∀ x y : ℕ, (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → x < y → g x < g y := by
        intro x y hx hy hxy
        dsimp [g, shift]
        split_ifs <;> omega
      have hg_inj : ∀ x y : ℕ, (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → g x = g y → x = y := by
        intro x y hx hy hxy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · exact ((hg_mono x y hx hy hlt).ne hxy).elim
        · exact heq
        · exact ((hg_mono y x hy hx hgt).ne hxy.symm).elim
      have hf2_inj : Set.InjOn f2 (U2 : Set (ℕ × ℕ)) := by
        intro d hd e he hfe
        have hdx := hU2_ext d hd
        have hex := hU2_ext e he
        exact Prod.ext
          (hg_inj d.1 e.1 hdx.1 hex.1 (congrArg Prod.fst hfe))
          (hg_inj d.2 e.2 hdx.2 hex.2 (congrArg Prod.snd hfe))
      have hU2_card : U2.card ≤ n2 - 3 := by
        rw [← card_image_of_injOn hf2_inj]
        apply ih n2 hn2_lt
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hmem := mem_filter.mp hd
          have hne_ab : d ≠ (a, b) := (mem_erase.mp hmem.1).1
          have hdd := hU d (mem_of_mem_erase hmem.1)
          have hdx := hU2_ext d hd
          rcases hdd with ⟨h1, h2, h3, h4⟩
          refine ⟨hg_mono d.1 d.2 hdx.1 hdx.2 h1, ?_, ?_, ?_⟩
          · dsimp [f2, g, n2, shift]; split_ifs <;> omega
          · intro heq
            dsimp [f2, g, shift] at heq
            split_ifs at heq with h1a h2a
            · omega
            · apply hne_ab; exact Prod.ext (by omega) (by omega)
            · omega
            · omega
          · rintro ⟨hz, hm⟩
            dsimp [f2, g, n2, shift] at hz hm
            apply h4
            split_ifs at hz hm with h1a h2a <;> omega
        · intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hdx := hU2_ext d hd
          have hex := hU2_ext e he
          have refl_lt {u v : ℕ} (hu : u ≤ a ∨ b ≤ u) (hv : v ≤ a ∨ b ≤ v) (h : g u < g v) :
              u < v := by
            by_contra! hle
            rcases eq_or_lt_of_le hle with rfl | hgt
            · exact lt_irrefl _ h
            · exact lt_asymm h (hg_mono v u hv hu hgt)
          apply hnc d (mem_of_mem_erase (mem_filter.mp hd).1)
            e (mem_of_mem_erase (mem_filter.mp he).1)
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · exact Or.inl ⟨refl_lt hdx.1 hex.1 c1, refl_lt hex.1 hdx.2 c2, refl_lt hdx.2 hex.2 c3⟩
          · exact Or.inr ⟨refl_lt hex.1 hdx.1 c1, refl_lt hdx.1 hex.2 c2, refl_lt hex.2 hdx.2 c3⟩
      dsimp [n1, n2, shift] at hU1_card hU2_card
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma triangulation_maximal {n : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T)
    {d : ℕ × ℕ} (hd : IsDiagonal n d) (hnc : ∀ e ∈ T, ¬ Cross d e) : d ∈ T := by
  by_contra hnot
  have hle : (insert d T).card ≤ n - 3 := by
    apply noncrossing_card_le n (insert d T)
    · intro e he
      rcases mem_insert.mp he with rfl | heT
      · exact hd
      · exact hT.2.1 e heT
    · intro e1 he1 e2 he2
      rcases mem_insert.mp he1 with rfl | h1 <;> rcases mem_insert.mp he2 with rfl | h2
      · unfold Cross; omega
      · exact hnc e2 h2
      · intro hcr; exact hnc e1 h1 (by unfold Cross at hcr ⊢; exact hcr.symm)
      · exact hT.2.2 e1 h1 e2 h2
  rw [card_insert_of_notMem hnot, hT.1] at hle
  omega

private lemma catalan_upper (n : ℕ) (hn : 3 ≤ n) :
    ∀ S : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ S, IsTriangulation n T) → S.card ≤ catalan (n - 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hS
    by_cases hn3 : n = 3
    · subst hn3
      have hsub : S ⊆ {∅} := by
        intro T hT
        rw [mem_singleton, ← card_eq_zero]
        exact (hS T hT).1
      exact (card_le_card hsub).trans (by simp)
    have hn4 : 4 ≤ n := by omega
    -- For each triangulation T, find apex k in Icc 1 (n - 2)
    let apex (T : Finset (ℕ × ℕ)) : ℕ :=
      ((Icc 1 (n - 2)).filter (fun m => m = 1 ∨ (0, m) ∈ T)).max'
        ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩⟩
    have hapex_mem (T : Finset (ℕ × ℕ)) :
        1 ≤ apex T ∧ apex T ≤ n - 2 ∧ (apex T = 1 ∨ (0, apex T) ∈ T) := by
      have hm := max'_mem ((Icc 1 (n - 2)).filter (fun m => m = 1 ∨ (0, m) ∈ T))
        ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩⟩
      have hmf := mem_filter.mp hm
      have hmi := mem_Icc.mp hmf.1
      exact ⟨hmi.1, hmi.2, hmf.2⟩
    have hapex_max (T : Finset (ℕ × ℕ)) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 2)
        (h0m : (0, m) ∈ T) : m ≤ apex T := by
      apply le_max'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm2⟩, Or.inr h0m⟩
    have hapex_right {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T)
        (hk : apex T < n - 2) : (apex T, n - 1) ∈ T := by
      have ha := hapex_mem T
      apply triangulation_maximal hT ⟨by omega, by omega, by omega, by omega⟩
      intro e he hcr
      have hed := hT.2.1 e he
      rcases hed with ⟨he1, he2, he3, he4⟩
      rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · omega
      · by_cases he0 : e.1 = 0
        · have he2_le : e.2 ≤ n - 2 := by omega
          have := hapex_max T e.2 (by omega) he2_le (by rwa [← he0])
          omega
        · rcases ha.2.2 with hk1 | h0k
          · omega
          · exact hT.2.2 (0, apex T) h0k e he (Or.inl ⟨by omega, by omega, by omega⟩)
    -- Partition S by apex T ∈ Icc 1 (n - 2)
    have hpart : S.card = ∑ k ∈ Icc 1 (n - 2), (S.filter (fun T => apex T = k)).card := by
      rw [← card_biUnion]
      · congr 1
        ext T
        simp only [mem_biUnion, mem_filter, mem_Icc]
        constructor
        · intro hT
          have ha := hapex_mem T
          exact ⟨apex T, ⟨ha.1, ha.2.1⟩, hT, rfl⟩
        · rintro ⟨_, _, hT, _⟩
          exact hT
      · intro i _ j _ hij
        exact disjoint_filter.mpr (fun T _ h1 h2 => hij (h1.symm.trans h2))
    rw [hpart]
    -- Bound each slice S_k = S.filter (fun T => apex T = k) by catalan (k - 1) * catalan (n - 2 - k)
    have hslice (k : ℕ) (hk : k ∈ Icc 1 (n - 2)) :
        (S.filter (fun T => apex T = k)).card ≤ catalan (k - 1) * catalan (n - 2 - k) := by
      have hk1 := (mem_Icc.mp hk).1
      have hk2 := (mem_Icc.mp hk).2
      let Sk := S.filter (fun T => apex T = k)
      let leftPart (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
        T.filter (fun d => d.2 ≤ k ∧ d ≠ (0, k))
      let rightPart (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
        (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))).image (fun d => (d.1 - k, d.2 - k))
      have hdecomp : ∀ T ∈ Sk,
          (∀ d ∈ T, d = (0, k) ∨ d = (k, n - 1) ∨ (d.2 ≤ k ∧ d ≠ (0, k)) ∨
            (k ≤ d.1 ∧ d ≠ (k, n - 1))) := by
        intro T hT d hd
        have hTS := (mem_filter.mp hT).1
        have hTk : apex T = k := (mem_filter.mp hT).2
        have htri := hS T hTS
        have hdd := htri.2.1 d hd
        rcases hdd with ⟨h1, h2, h3, h4⟩
        by_cases hd0 : d = (0, k)
        · exact Or.inl hd0
        by_cases hdn : d = (k, n - 1)
        · exact Or.inr (Or.inl hdn)
        by_cases hle : d.2 ≤ k
        · exact Or.inr (Or.inr (Or.inl ⟨hle, hd0⟩))
        by_cases hge : k ≤ d.1
        · exact Or.inr (Or.inr (Or.inr ⟨hge, hdn⟩))
        -- Remaining impossible case: d.1 < k < d.2
        exfalso
        by_cases hd10 : d.1 = 0
        · have hd2_le : d.2 ≤ n - 2 := by omega
          have := hapex_max T d.2 (by omega) hd2_le (by rwa [← hd10])
          omega
        · have ha := hapex_mem T
          rw [hTk] at ha
          rcases ha.2.2 with hk1' | h0k
          · omega
          · exact htri.2.2 (0, k) h0k d hd (Or.inl ⟨by omega, by omega, by omega⟩)
      have hLR_tri : ∀ T ∈ Sk,
          (if k = 1 then leftPart T = ∅ else IsTriangulation (k + 1) (leftPart T)) ∧
          (if k = n - 2 then rightPart T = ∅ else IsTriangulation (n - k) (rightPart T)) := by
        intro T hT
        have hTS := (mem_filter.mp hT).1
        have hTk : apex T = k := (mem_filter.mp hT).2
        have htri := hS T hTS
        have hL_diag : ∀ d ∈ leftPart T, IsDiagonal (k + 1) d := by
          intro d hd
          have hm := mem_filter.mp hd
          have hdd := htri.2.1 d hm.1
          refine ⟨hdd.1, by omega, hdd.2.2.1, ?_⟩
          rintro ⟨h1, h2⟩
          exact hm.2.2 (Prod.ext h1 (by omega))
        have hL_nc : ∀ d ∈ leftPart T, ∀ e ∈ leftPart T, ¬ Cross d e := fun d hd e he =>
          htri.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
        have hR_raw_diag : ∀ d ∈ T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1)),
            IsDiagonal (n - k) (d.1 - k, d.2 - k) := by
          intro d hd
          have hm := mem_filter.mp hd
          have hkd : k ≤ d.1 := hm.2.1
          have hne : d ≠ (k, n - 1) := hm.2.2
          have hdd := htri.2.1 d hm.1
          rcases hdd with ⟨h1, h2, h3, h4⟩
          refine ⟨by omega, by omega, by omega, ?_⟩
          rintro ⟨ha, hb⟩
          exact hne (Prod.ext (by omega) (by omega))
        have hR_inj : Set.InjOn (fun d : ℕ × ℕ => (d.1 - k, d.2 - k))
            (T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1)) : Set (ℕ × ℕ)) := by
          intro d hd e he hfe
          have hd' := (mem_filter.mp hd).2.1
          have he' := (mem_filter.mp he).2.1
          have hd1 := (htri.2.1 d (mem_filter.mp hd).1).1
          have he1 := (htri.2.1 e (mem_filter.mp he).1).1
          have h1 : d.1 - k = e.1 - k := congrArg Prod.fst hfe
          have h2 : d.2 - k = e.2 - k := congrArg Prod.snd hfe
          exact Prod.ext (by omega) (by omega)
        have hR_nc : ∀ x ∈ rightPart T, ∀ y ∈ rightPart T, ¬ Cross x y := by
          intro x hx y hy hcr
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, rfl⟩ := mem_image.mp hy
          have hd' := (mem_filter.mp hd).2.1
          have he' := (mem_filter.mp he).2.1
          have hd1 := (htri.2.1 d (mem_filter.mp hd).1).1
          have he1 := (htri.2.1 e (mem_filter.mp he).1).1
          apply htri.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
          rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · dsimp only at c1 c2 c3; exact Or.inl ⟨by omega, by omega, by omega⟩
          · dsimp only at c1 c2 c3; exact Or.inr ⟨by omega, by omega, by omega⟩
        have hL_le : (leftPart T).card ≤ k + 1 - 3 :=
          noncrossing_card_le (k + 1) (leftPart T) hL_diag hL_nc
        have hR_le : (rightPart T).card ≤ n - k - 3 :=
          noncrossing_card_le (n - k) (rightPart T)
            (fun x hx => by obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; exact hR_raw_diag d hd) hR_nc
        -- Card equality: T ⊆ leftPart T ∪ rightRaw T ∪ (if 1 < k then {(0, k)} else ∅) ∪ (if k < n - 2 then {(k, n - 1)} else ∅)
        let E0 : Finset (ℕ × ℕ) := if 1 < k then {(0, k)} else ∅
        let E1 : Finset (ℕ × ℕ) := if k < n - 2 then {(k, n - 1)} else ∅
        let Rraw := T.filter (fun d => k ≤ d.1 ∧ d ≠ (k, n - 1))
        have hT_sub : T ⊆ leftPart T ∪ Rraw ∪ E0 ∪ E1 := by
          intro d hd
          rcases hdecomp T hT d hd with rfl | rfl | hL | hR
          · have : 1 < k := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
            simp [E0, this]
          · have : k < n - 2 := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
            simp [E1, this]
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd, hL⟩)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd, hR⟩)))
        have hT_card_le : T.card ≤ (leftPart T).card + Rraw.card + E0.card + E1.card := by
          calc T.card ≤ (leftPart T ∪ Rraw ∪ E0 ∪ E1).card := card_le_card hT_sub
            _ ≤ (leftPart T ∪ Rraw ∪ E0).card + E1.card := card_union_le _ _
            _ ≤ (leftPart T ∪ Rraw).card + E0.card + E1.card := by linarith [card_union_le (leftPart T ∪ Rraw) E0]
            _ ≤ (leftPart T).card + Rraw.card + E0.card + E1.card := by linarith [card_union_le (leftPart T) Rraw]
        have hRcard : Rraw.card = (rightPart T).card := (card_image_of_injOn hR_inj).symm
        have hE0 : E0.card = if 1 < k then 1 else 0 := by dsimp [E0]; split_ifs <;> simp
        have hE1 : E1.card = if k < n - 2 then 1 else 0 := by dsimp [E1]; split_ifs <;> simp
        have hTcard : T.card = n - 3 := htri.1
        rw [hTcard, hRcard, hE0, hE1] at hT_card_le
        have hsum_eq : (leftPart T).card = k + 1 - 3 ∧ (rightPart T).card = n - k - 3 := by
          split_ifs at hT_card_le <;> omega
        constructor
        · split_ifs with hk1'
          · rw [← card_eq_zero]; omega
          · exact ⟨hsum_eq.1, hL_diag, hL_nc⟩
        · split_ifs with hk2'
          · rw [← card_eq_zero]; omega
          · exact ⟨hsum_eq.2, fun x hx => by obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; exact hR_raw_diag d hd, hR_nc⟩
      -- Injectivity of T ↦ (leftPart T, rightPart T) on Sk
      have hpair_inj : Set.InjOn (fun T => (leftPart T, rightPart T)) (Sk : Set (Finset (ℕ × ℕ))) := by
        intro T1 hT1 T2 hT2 heq
        have hL_eq : leftPart T1 = leftPart T2 := congrArg Prod.fst heq
        have hR_eq : rightPart T1 = rightPart T2 := congrArg Prod.snd heq
        have hrec (T : Finset (ℕ × ℕ)) (hT : T ∈ Sk) :
            T = leftPart T ∪ (rightPart T).image (fun d => (d.1 + k, d.2 + k)) ∪
              (if 1 < k then {(0, k)} else ∅) ∪ (if k < n - 2 then {(k, n - 1)} else ∅) := by
          have hTS := (mem_filter.mp hT).1
          have hTk : apex T = k := (mem_filter.mp hT).2
          have htri := hS T hTS
          ext d
          dsimp only [leftPart, rightPart]
          simp only [mem_union, mem_image, mem_filter]
          constructor
          · intro hd
            rcases hdecomp T hT d hd with rfl | rfl | hL | hR
            · have : 1 < k := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
              left; right; simp [this]
            · have : k < n - 2 := by have := (htri.2.1 _ hd).2.2.1; dsimp at this; omega
              right; simp [this]
            · left; left; left; exact ⟨hd, hL⟩
            · left; left; right
              refine ⟨(d.1 - k, d.2 - k), ⟨d, ⟨hd, hR⟩, rfl⟩, ?_⟩
              have hd1 := (htri.2.1 d hd).1
              exact Prod.ext (by omega) (by omega)
          · rintro (((⟨hd, _⟩ | ⟨x, ⟨e, ⟨he, he1, _⟩, rfl⟩, rfl⟩) | h0k) | hkn)
            · exact hd
            · have he_lt := (htri.2.1 e he).1
              convert he using 1
              exact Prod.ext (by omega) (by omega)
            · split_ifs at h0k with h1k
              · rw [mem_singleton.mp h0k]
                have ha := hapex_mem T; rw [hTk] at ha
                exact ha.2.2.resolve_left (by omega)
              · exact (notMem_empty _ h0k).elim
            · split_ifs at hkn with hkn'
              · rw [mem_singleton.mp hkn]
                have := hapex_right htri (by omega)
                rwa [hTk] at this
              · exact (notMem_empty _ hkn).elim
        rw [hrec T1 hT1, hrec T2 hT2, hL_eq, hR_eq]
      -- Bound Sk.card ≤ (Sk.image leftPart).card * (Sk.image rightPart).card
      have hprod_le : Sk.card ≤ (Sk.image leftPart).card * (Sk.image rightPart).card := by
        rw [← card_image_of_injOn hpair_inj, ← card_product]
        apply card_le_card
        intro p hp
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem leftPart hT, mem_image_of_mem rightPart hT⟩
      have hL_bound : (Sk.image leftPart).card ≤ catalan (k - 1) := by
        by_cases hk1' : k = 1
        · subst hk1'
          have hsub : Sk.image leftPart ⊆ {∅} := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).1
            simp only [ite_true] at this
            exact mem_singleton.mpr this
          exact (card_le_card hsub).trans (by simp)
        · have hk3 : 3 ≤ k + 1 := by omega
          have hklt : k + 1 < n := by omega
          have htriL : ∀ A ∈ Sk.image leftPart, IsTriangulation (k + 1) A := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).1
            simpa [hk1'] using this
          simpa [show k + 1 - 2 = k - 1 by omega] using ih (k + 1) hklt hk3 (Sk.image leftPart) htriL
      have hR_bound : (Sk.image rightPart).card ≤ catalan (n - 2 - k) := by
        by_cases hk2' : k = n - 2
        · have hsub : Sk.image rightPart ⊆ {∅} := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).2
            simp only [hk2', ite_true] at this
            exact mem_singleton.mpr this
          rw [show n - 2 - k = 0 by omega]
          exact (card_le_card hsub).trans (by simp)
        · have hk3 : 3 ≤ n - k := by omega
          have hklt : n - k < n := by omega
          have htriR : ∀ A ∈ Sk.image rightPart, IsTriangulation (n - k) A := by
            intro A hA
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hA
            have := (hLR_tri T hT).2
            simpa [hk2'] using this
          simpa [show n - k - 2 = n - 2 - k by omega] using ih (n - k) hklt hk3 (Sk.image rightPart) htriR
      exact hprod_le.trans (Nat.mul_le_mul hL_bound hR_bound)
    calc ∑ k ∈ Icc 1 (n - 2), (S.filter (fun T => apex T = k)).card
        ≤ ∑ k ∈ Icc 1 (n - 2), catalan (k - 1) * catalan (n - 2 - k) := sum_le_sum hslice
      _ = ∑ i ∈ range (n - 2), catalan i * catalan (n - 3 - i) := by
          symm
          apply sum_nbij (fun i => i + 1)
          · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro i _ j _ h; dsimp only at h; omega
          · intro k hk
            rw [mem_coe, mem_Icc] at hk
            exact ⟨k - 1, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro i hi
            rw [mem_range] at hi
            congr 1
            exact congrArg catalan (by omega)
      _ = catalan (n - 2) := by
          have hn2 : n - 2 = (n - 3) + 1 := by omega
          rw [hn2, catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => catalan i * catalan j)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-114646.R2.lean (via LTS Wiki)
/-- The order-preserving relabeling of a subpolygon reflects crossings. -/
private lemma cross_of_compress {V : Set ℕ} {f : ℕ → ℕ} (hf : StrictMonoOn f V)
    {d e : ℕ × ℕ} (hd₁ : d.1 ∈ V) (hd₂ : d.2 ∈ V)
    (he₁ : e.1 ∈ V) (he₂ : e.2 ∈ V) :
    Cross (f d.1, f d.2) (f e.1, f e.2) → Cross d e := by
  intro h
  have reflect {x y : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hxy : f x < f y) : x < y := by
    by_contra! h'
    exact (not_le_of_gt hxy) (hf.monotoneOn hy hx h')
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact Or.inl ⟨reflect hd₁ he₁ h₁, reflect he₁ hd₂ h₂, reflect hd₂ he₂ h₃⟩
  · exact Or.inr ⟨reflect he₁ hd₁ h₁, reflect hd₁ he₂ h₂, reflect he₂ hd₂ h₃⟩

/-- Label each compatible diagonal by its side of the cut and its local coordinates. -/
private lemma cut_labels {n a b : ℕ} (hc : IsDiagonal n (a, b)) :
    let Q : Set (ℕ × ℕ) := {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d}
    ∃ f : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ),
      Set.InjOn f Q ∧
      (∀ d ∈ Q, ∀ x,
        (f d = Sum.inl x → IsDiagonal (b - a + 1) x) ∧
        (f d = Sum.inr x → IsDiagonal (n - (b - a - 1)) x)) ∧
      (∀ d ∈ Q, ∀ e ∈ Q, ¬ Cross d e → ∀ x y,
        (f d = Sum.inl x → f e = Sum.inl y → ¬ Cross x y) ∧
        (f d = Sum.inr x → f e = Sum.inr y → ¬ Cross x y)) := by
  dsimp only
  obtain ⟨hab, hbn, hab', hwrap⟩ := hc
  change a < b at hab
  change b < n at hbn
  change a + 1 ≠ b at hab'
  change ¬ (a = 0 ∧ b = n - 1) at hwrap
  let I : Set ℕ := {x | a ≤ x}
  let O : Set ℕ := {x | x ≤ a ∨ b ≤ x}
  let g (x : ℕ) := x - a
  let j (x : ℕ) := if x ≤ a then x else x - (b - a - 1)
  let f (d : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
    if a ≤ d.1 ∧ d.2 ≤ b then .inl (g d.1, g d.2) else .inr (j d.1, j d.2)
  have hgi : StrictMonoOn g I := by
    intro x hx y _ hxy
    change a ≤ x at hx
    dsimp [g]
    omega
  have hjo : StrictMonoOn j O := by
    intro x hx y hy hxy
    change x ≤ a ∨ b ≤ x at hx
    change y ≤ a ∨ b ≤ y at hy
    dsimp [j]
    split_ifs <;> omega
  have outside {d : ℕ × ℕ} (hdiag : IsDiagonal n d) (hncr : ¬ Cross (a, b) d)
      (h : ¬ (a ≤ d.1 ∧ d.2 ≤ b)) : d.1 ∈ O ∧ d.2 ∈ O := by
    have hxy := hdiag.1
    change ¬ ((a < d.1 ∧ d.1 < b ∧ b < d.2) ∨
      (d.1 < a ∧ a < d.2 ∧ d.2 < b)) at hncr
    change (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2)
    omega
  have left_vertices {d : ℕ × ℕ} (hd : IsDiagonal n d)
      (h : a ≤ d.1 ∧ d.2 ≤ b) : d.1 ∈ I ∧ d.2 ∈ I :=
    ⟨h.1, h.1.trans hd.1.le⟩
  have left_diagonal {d : ℕ × ℕ} (hd : IsDiagonal n d) (hne : d ≠ (a, b))
      (h : a ≤ d.1 ∧ d.2 ≤ b) : IsDiagonal (b - a + 1) (g d.1, g d.2) := by
    rcases d with ⟨x, y⟩
    simp only [IsDiagonal] at hd ⊢
    dsimp [g] at h ⊢
    simp only [ne_eq, Prod.mk.injEq] at hne
    omega
  have right_diagonal {d : ℕ × ℕ} (hd : IsDiagonal n d) (hne : d ≠ (a, b))
      (h : d.1 ∈ O ∧ d.2 ∈ O) : IsDiagonal (n - (b - a - 1)) (j d.1, j d.2) := by
    rcases d with ⟨x, y⟩
    simp only [IsDiagonal] at hd ⊢
    change (x ≤ a ∨ b ≤ x) ∧ (y ≤ a ∨ b ≤ y) at h
    simp only [ne_eq, Prod.mk.injEq] at hne
    dsimp [j]
    split_ifs <;> omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro d hd e he heq
    obtain ⟨hdd, _, hdc⟩ := hd
    obtain ⟨hed, _, hec⟩ := he
    by_cases hdl : a ≤ d.1 ∧ d.2 ≤ b <;> by_cases hel : a ≤ e.1 ∧ e.2 ≤ b
    · simp only [f, if_pos hdl, if_pos hel, Sum.inl.injEq, Prod.mk.injEq] at heq
      obtain ⟨hd₁, hd₂⟩ := left_vertices hdd hdl
      obtain ⟨he₁, he₂⟩ := left_vertices hed hel
      exact Prod.ext (hgi.injOn hd₁ he₁ heq.1) (hgi.injOn hd₂ he₂ heq.2)
    · simp [f, hdl, hel] at heq
    · simp [f, hdl, hel] at heq
    · simp only [f, if_neg hdl, if_neg hel, Sum.inr.injEq, Prod.mk.injEq] at heq
      obtain ⟨hd₁, hd₂⟩ := outside hdd hdc hdl
      obtain ⟨he₁, he₂⟩ := outside hed hec hel
      exact Prod.ext (hjo.injOn hd₁ he₁ heq.1) (hjo.injOn hd₂ he₂ heq.2)
  · rintro d ⟨hdd, hdne, hdc⟩ x
    by_cases hdl : a ≤ d.1 ∧ d.2 ≤ b
    · simp only [f, if_pos hdl, Sum.inl.injEq, Sum.inl_ne_inr, false_implies, and_true]
      rintro rfl
      exact left_diagonal hdd hdne hdl
    · simp only [f, if_neg hdl, Sum.inr.injEq, Sum.inr_ne_inl, false_implies, true_and]
      rintro rfl
      exact right_diagonal hdd hdne (outside hdd hdc hdl)
  · rintro d ⟨hdd, _, hdc⟩ e ⟨hed, _, hec⟩ hnc x y
    by_cases hdl : a ≤ d.1 ∧ d.2 ≤ b <;> by_cases hel : a ≤ e.1 ∧ e.2 ≤ b
    · simp only [f, if_pos hdl, if_pos hel, Sum.inl.injEq, Sum.inl_ne_inr, false_implies,
        and_true]
      rintro rfl rfl h
      obtain ⟨hd₁, hd₂⟩ := left_vertices hdd hdl
      obtain ⟨he₁, he₂⟩ := left_vertices hed hel
      exact hnc (cross_of_compress hgi hd₁ hd₂ he₁ he₂ h)
    · simp [f, hdl, hel]
    · simp [f, hdl, hel]
    · simp only [f, if_neg hdl, if_neg hel, Sum.inr.injEq, Sum.inr_ne_inl, false_implies,
        true_and]
      rintro rfl rfl h
      obtain ⟨hd₁, hd₂⟩ := outside hdd hdc hdl
      obtain ⟨he₁, he₂⟩ := outside hed hec hel
      exact hnc (cross_of_compress hjo hd₁ hd₂ he₁ he₂ h)

private lemma cut_sets {n a b : ℕ} (hc : IsDiagonal n (a, b)) :
    let Q : Set (ℕ × ℕ) := {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d}
    let P (T : Finset (ℕ × ℕ)) := (↑(T.erase (a, b)) : Set (ℕ × ℕ)) ⊆ Q
    ∃ f : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ),
      (∀ T, P T → (∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) →
        let U := (T.erase (a, b)).image f
        U.card = (T.erase (a, b)).card ∧
        (∀ d ∈ U.toLeft, IsDiagonal (b - a + 1) d) ∧
        (∀ d ∈ U.toLeft, ∀ e ∈ U.toLeft, ¬ Cross d e) ∧
        (∀ d ∈ U.toRight, IsDiagonal (n - (b - a - 1)) d) ∧
        (∀ d ∈ U.toRight, ∀ e ∈ U.toRight, ¬ Cross d e)) ∧
      (∀ T U, P T → P U →
        (T.erase (a, b)).image f = (U.erase (a, b)).image f →
        T.erase (a, b) = U.erase (a, b)) := by
  obtain ⟨f, hinj, hdiag, hcr⟩ := cut_labels hc
  refine ⟨f, ?_, ?_⟩
  · intro T hT hnc
    dsimp only
    have left {d} (hd : d ∈ ((T.erase (a, b)).image f).toLeft) :=
      mem_image.mp (mem_toLeft.mp hd)
    have right {d} (hd : d ∈ ((T.erase (a, b)).image f).toRight) :=
      mem_image.mp (mem_toRight.mp hd)
    refine ⟨card_image_of_injOn (fun _ hd _ he => hinj (hT hd) (hT he)), ?_, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨x, hx, heq⟩ := left hd
      exact (hdiag x (hT hx) d).1 heq
    · intro d hd e he
      obtain ⟨x, hx, hx'⟩ := left hd
      obtain ⟨y, hy, hy'⟩ := left he
      exact (hcr x (hT hx) y (hT hy) (hnc x (mem_of_mem_erase hx) y
        (mem_of_mem_erase hy)) d e).1 hx' hy'
    · intro d hd
      obtain ⟨x, hx, heq⟩ := right hd
      exact (hdiag x (hT hx) d).2 heq
    · intro d hd e he
      obtain ⟨x, hx, hx'⟩ := right hd
      obtain ⟨y, hy, hy'⟩ := right he
      exact (hcr x (hT hx) y (hT hy) (hnc x (mem_of_mem_erase hx) y
        (mem_of_mem_erase hy)) d e).2 hx' hy'
  · intro T U hT hU heq
    have sub {T U : Finset (ℕ × ℕ)}
        (hT : ∀ d ∈ T, IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d)
        (hU : ∀ d ∈ U, IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d)
        (h : T.image f ⊆ U.image f) : T ⊆ U := by
      intro d hd
      obtain ⟨e, he, heq⟩ := mem_image.mp (h (mem_image_of_mem f hd))
      have hde := hinj (hU e he) (hT d hd) heq
      rwa [hde] at he
    exact Subset.antisymm
      (sub (fun _ hd => hT hd) (fun _ hd => hU hd) heq.le)
      (sub (fun _ hd => hU hd) (fun _ hd => hT hd) heq.ge)

private lemma cut_sizes {n a b : ℕ} (hc : IsDiagonal n (a, b)) :
    3 ≤ b - a + 1 ∧ b - a + 1 < n ∧ 3 ≤ n - (b - a - 1) ∧
    n - (b - a - 1) < n ∧ (b - a + 1) + (n - (b - a - 1)) = n + 2 := by
  simp only [IsDiagonal] at hc
  omega

/-- A noncrossing set of diagonals has at most the cardinality of a triangulation. -/
private lemma partial_bound (n : ℕ) (T : Finset (ℕ × ℕ))
    (hD : ∀ d ∈ T, IsDiagonal n d) (hC : ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) :
    T.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases h : T.Nonempty
    · obtain ⟨⟨a, b⟩, hcT⟩ := h
      have hc := hD _ hcT
      obtain ⟨_, hl, _, hr, hsum⟩ := cut_sizes hc
      obtain ⟨f, hsplit, _⟩ := cut_sets hc
      let U := (T.erase (a, b)).image f
      have hP : (↑(T.erase (a, b)) : Set (ℕ × ℕ)) ⊆
          {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d} := by
        intro d hd
        exact ⟨hD d (mem_of_mem_erase hd), ne_of_mem_erase hd,
          hC _ hcT d (mem_of_mem_erase hd)⟩
      obtain ⟨hcard, hld, hlc, hrd, hrc⟩ := hsplit T hP hC
      have hleft := ih _ hl U.toLeft hld hlc
      have hright := ih _ hr U.toRight hrd hrc
      have htotal : U.toLeft.card + U.toRight.card + 1 = T.card := by
        rw [card_toLeft_add_card_toRight, hcard, card_erase_add_one hcT]
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- The two induced triangulations together determine the original triangulation. -/
private lemma cut_family {n a b : ℕ} {S : Finset (Finset (ℕ × ℕ))}
    (hc : IsDiagonal n (a, b)) (hS : ∀ T ∈ S, IsTriangulation n T ∧ (a, b) ∈ T) :
    ∃ f : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ),
      let L := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toLeft
      let R := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toRight
      S.card ≤ (S.image L).card * (S.image R).card ∧
      (∀ T ∈ S.image L, IsTriangulation (b - a + 1) T) ∧
      (∀ T ∈ S.image R, IsTriangulation (n - (b - a - 1)) T) := by
  obtain ⟨f, hsplit, hrecover⟩ := cut_sets hc
  refine ⟨f, ?_⟩
  dsimp only
  have hP {T} (hT : T ∈ S) : (↑(T.erase (a, b)) : Set (ℕ × ℕ)) ⊆
      {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d} := by
    intro d hd
    obtain ⟨⟨_, hdiag, hnc⟩, hcut⟩ := hS T hT
    exact ⟨hdiag d (mem_of_mem_erase hd), ne_of_mem_erase hd,
      hnc _ hcut d (mem_of_mem_erase hd)⟩
  let L := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toLeft
  let R := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toRight
  have local_tri {T} (hT : T ∈ S) :
      IsTriangulation (b - a + 1) (L T) ∧
      IsTriangulation (n - (b - a - 1)) (R T) := by
    obtain ⟨⟨hcard, _, hnc⟩, hcut⟩ := hS T hT
    obtain ⟨hs, hld, hlc, hrd, hrc⟩ := hsplit T (hP hT) hnc
    have hL := partial_bound _ _ hld hlc
    have hR := partial_bound _ _ hrd hrc
    have htotal : (L T).card + (R T).card + 1 = T.card := by
      dsimp only [L, R]
      rw [card_toLeft_add_card_toRight, hs, card_erase_add_one hcut]
    change (L T).card ≤ b - a + 1 - 3 at hL
    change (R T).card ≤ n - (b - a - 1) - 3 at hR
    obtain ⟨_, _, _, _, hsum⟩ := cut_sizes hc
    exact ⟨⟨by omega, hld, hlc⟩, ⟨by omega, hrd, hrc⟩⟩
  change S.card ≤ (S.image L).card * (S.image R).card ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_product]
    apply card_le_card_of_injOn (fun T => (L T, R T))
    · intro T hT
      exact mem_product.mpr ⟨mem_image_of_mem _ hT, mem_image_of_mem _ hT⟩
    · intro T hT U hU hEq
      have hLeft : L T = L U := congrArg Prod.fst hEq
      have hRight : R T = R U := congrArg Prod.snd hEq
      have hm : (T.erase (a, b)).image f = (U.erase (a, b)).image f := by
        calc
          _ = (L T).disjSum (R T) := toLeft_disjSum_toRight.symm
          _ = (L U).disjSum (R U) := by rw [hLeft, hRight]
          _ = _ := toLeft_disjSum_toRight
      have hErase := hrecover T U (hP hT) (hP hU) hm
      calc
        T = insert (a, b) (T.erase (a, b)) := (insert_erase (hS T hT).2).symm
        _ = insert (a, b) (U.erase (a, b)) := by rw [hErase]
        _ = U := insert_erase (hS U hU).2
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    exact (local_tri hU).1
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    exact (local_tri hU).2

private lemma catalan_step (m : ℕ) : (m + 2) * catalan (m + 1) = (4 * m + 2) * catalan m := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ m)
  rw [succ_mul_catalan_eq_centralBinom (m + 1), Nat.succ_mul_centralBinom_succ,
    ← succ_mul_catalan_eq_centralBinom m]
  simp only [Nat.succ_eq_add_one]
  ring

private lemma catalan_ratio_mono {a b k : ℕ} (hab : a ≤ b)
    (h : k * catalan a ≤ catalan b) : k * catalan (a + 1) ≤ catalan (b + 1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (a + 2) * (b + 2) by positivity)
  calc
    (a + 2) * (b + 2) * (k * catalan (a + 1)) =
        (b + 2) * k * ((a + 2) * catalan (a + 1)) := by ring
    _ = ((b + 2) * (4 * a + 2)) * (k * catalan a) := by rw [catalan_step]; ring
    _ ≤ ((a + 2) * (4 * b + 2)) * catalan b := by
      refine Nat.mul_le_mul ?_ h
      nlinarith only [hab]
    _ = (a + 2) * ((b + 2) * catalan (b + 1)) := by rw [catalan_step]; ring
    _ = (a + 2) * (b + 2) * catalan (b + 1) := by ring

private lemma catalan_mul_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    catalan a * catalan b ≤ catalan (a + b - 1) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  clear hb
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1).succ - 1 = (a + b.succ - 1) + 1 by omega]
    exact catalan_ratio_mono (by omega) ih

private lemma count_one (h1 : OMA.R_mo_114646_R2.H1) {n : ℕ} {d : ℕ × ℕ}
    {S : Finset (Finset (ℕ × ℕ))} (hS : ∀ T ∈ S, IsTriangulation n T ∧ d ∈ T) :
    S.card ≤ catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1) := by
  by_cases h : S.Nonempty
  · obtain ⟨a, b⟩ := d
    obtain ⟨T, hT⟩ := h
    have hc := (hS T hT).1.2.1 _ (hS T hT).2
    obtain ⟨f, hcard, hL, hR⟩ := cut_family hc hS
    obtain ⟨hl, _, hr, _, _⟩ := cut_sizes hc
    have h := hcard.trans (Nat.mul_le_mul (h1 _ hl _ hL) (h1 _ hr _ hR))
    have hl' : b - a + 1 - 2 = b - a - 1 := by omega
    have hr' : n - (b - a - 1) - 2 = n - (b - a) - 1 := by omega
    simpa only [hl', hr'] using h
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma cut_weight_le {n : ℕ} {d : ℕ × ℕ} (hd : IsDiagonal n d) :
    catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1) ≤ catalan (n - 3) := by
  obtain ⟨a, b⟩ := d
  obtain ⟨hl, _, hr, _, hsum⟩ := cut_sizes hd
  have h := catalan_mul_positive (a := b - a - 1) (b := n - (b - a) - 1)
    (by omega) (by omega)
  rwa [show b - a - 1 + (n - (b - a) - 1) - 1 = n - 3 by omega] at h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-114646.R1.lean (via LTS Wiki)
/-- The cyclic shift is injective, preserves triangulations and carries
every triangulation to one with no shared diagonal. -/
lemma rotate_tri (n : ℕ) (r : ℕ × ℕ → ℕ × ℕ)
    (hr : ∀ d, r d = if d.1 < d.2 ∧ d.2 < n then
        if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1)
      else d) :
    Function.Injective r ∧ ∀ (T : Finset (ℕ × ℕ)), IsTriangulation n T →
      IsTriangulation n (T.image r) ∧ Disjoint T (T.image r) := by
  have hinj : Function.Injective r := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    rw [hr, hr] at he
    dsimp only at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega
  refine ⟨hinj, ?_⟩
  intro T ht
  have hrot (d : ℕ × ℕ) (hd : d ∈ T) : r d =
      if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1) := by
    rw [hr, if_pos ⟨(ht.2.1 _ hd).1, (ht.2.1 _ hd).2.1⟩]
  constructor
  · refine ⟨(Finset.card_image_of_injective T hinj).trans ht.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      have hg := ht.2.1 d hd
      rw [hrot d hd]
      unfold IsDiagonal at *
      split_ifs <;> dsimp only <;> simp only [false_and, not_false_eq_true, and_true] <;> omega
    · intro a ha b hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      have hg := ht.2.2 d hd e he
      have hdg := ht.2.1 d hd
      have heg := ht.2.1 e he
      rw [hrot d hd, hrot e he]
      unfold IsDiagonal at hdg heg
      unfold Cross at hg ⊢
      split_ifs <;> dsimp only <;> omega
  · apply Finset.disjoint_left.mpr
    intro a ha hrange
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hrange
    have no := ht.2.2 d hd (r d) ha
    have hg := ht.2.1 d hd
    rw [hrot d hd] at no
    unfold Cross at no
    unfold IsDiagonal at hg
    split_ifs at no <;> dsimp only at no <;> omega

/-- Replace all members missing d by disjoint partners in its star.
They cannot coincide with any original member by intersection. -/
theorem match_bound {n : ℕ} (S : Finset (Finset (ℕ × ℕ)))
    (tri : ∀ T ∈ S, IsTriangulation n T)
    (hit : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    {d : ℕ × ℕ} (hd : IsDiagonal n d)
    (f : Finset (ℕ × ℕ) → Finset (ℕ × ℕ))
    (inj : Set.InjOn f (↑(S.filter (fun T => d ∉ T)) : Set _))
    (partner : ∀ T ∈ S.filter (fun T => d ∉ T),
      IsTriangulation n (f T) ∧ d ∈ f T ∧ Disjoint T (f T)) :
    S.card ≤ catalan (n-3) := by
  let A := S.filter (fun T => d ∈ T)
  let B := S.filter (fun T => d ∉ T)
  have dj : Disjoint A (B.image f) := by
    refine disjoint_left.mpr ?_
    intro U hu h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx⟩ := hit T (mem_filter.mp ht).1 _ (mem_filter.mp hu).1
    exact disjoint_left.mp (partner T ht).2.2 (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have eq : (A ∪ B.image f).card = S.card := by
    rw [card_union_of_disjoint dj,card_image_iff.mpr inj]
    exact card_filter_add_card_filter_not (s:=S) (fun T => d ∈ T)
  rw [← eq]
  apply le_trans _ (cut_weight_le hd)
  apply count_one (show OMA.R_mo_114646_R2.H1 from catalan_upper)
  intro U hu
  rcases mem_union.mp hu with h|h
  · exact ⟨tri U (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  obtain ⟨T,ht,rfl⟩ := mem_image.mp h
  exact ⟨(partner T ht).1,(partner T ht).2.1⟩

theorem pair_bound (matching : H1) {n : ℕ} (hn : 6 ≤ n)
    (S : Finset (Finset (ℕ × ℕ)))
    (tri : ∀ T ∈ S, IsTriangulation n T)
    (hit : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    {x y : ℕ × ℕ} (hx : IsDiagonal n x) (hy : IsDiagonal n y)
    (cover : ∀ T ∈ S, x ∈ T ∨ y ∈ T) : S.card ≤ catalan (n-3) := by
  by_cases same : x = y
  · subst y
    apply le_trans _ (cut_weight_le hx)
    apply count_one (show OMA.R_mo_114646_R2.H1 from catalan_upper)
    exact fun T ht => ⟨tri T ht,(cover T ht).elim id id⟩
  let r := fun d : ℕ × ℕ =>
    if d.1 < d.2 ∧ d.2 < n then
      if d.2 + 1 = n then (0,d.1+1) else (d.1+1,d.2+1)
    else d
  obtain ⟨ri,rr⟩ := rotate_tri n r (fun _ => rfl)
  have via (a b : ℕ × ℕ) (db : IsDiagonal n b) (eq : r a = b)
      (meet : ∀ T ∈ S, a ∈ T ∨ b ∈ T) : S.card ≤ catalan (n-3) := by
    apply match_bound S tri hit db (Finset.image r)
    · exact (Finset.image_injective ri).injOn
    intro T ht
    obtain ⟨ts,nb⟩ := mem_filter.mp ht
    exact ⟨(rr T (tri T ts)).1,eq ▸ mem_image_of_mem r ((meet T ts).resolve_right nb),
      (rr T (tri T ts)).2⟩
  by_cases rx : r x = y
  · exact via x y hy rx cover
  by_cases ry : r y = x
  · exact via y x hx ry (fun T ht => (cover T ht).symm)
  obtain ⟨d,hd,solve⟩ := matching n hn x y hx hy same ⟨rx,ry⟩
  have valid : IsDiagonal n d := by
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> assumption
  obtain ⟨f,inj,partner⟩ := solve (S.filter fun T => d ∉ T) (by
    intro T ht
    obtain ⟨ts,nb⟩ := mem_filter.mp ht
    exact ⟨tri T ts,cover T ts,nb⟩)
  exact match_bound S tri hit valid f inj partner

theorem main : H1 → H2 → OMA.R_mo_114646_R2.H2 := by
  intro small large n hn S tri hit maxi _
  by_cases empty : S = ∅
  · simp [empty]
  by_cases pair : ∃ x y, IsDiagonal n x ∧ IsDiagonal n y ∧
      ∀ T ∈ S, x ∈ T ∨ y ∈ T
  · obtain ⟨x,y,hx,hy,cover⟩ := pair
    exact pair_bound small hn S tri hit hx hy cover
  push Not at pair
  exact large_generators large hn S (nonempty_iff_ne_empty.mpr empty) tri hit maxi pair

end OMA.R_mo_114646_R2_H2_R2
