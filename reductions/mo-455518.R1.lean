import OMAStatements.S_mo_455518

namespace OMA.R_mo_455518_R1

open Finset OMA.S_mo_455518

/-- Compress the top levels of a set family in which every coordinate outside E
can be deleted above the cutoff. At level k, there are at least k-|E| permitted
deletions per source and at most |U|-k+1 insertions per target. -/
private theorem compress (P : Finset (Finset ℕ)) (U E : Finset ℕ) (cut : ℕ)
    (huniv : ∀ X ∈ P, X ⊆ U)
    (hcut : U.card + E.card ≤ 2 * cut + 1)
    (hdel : ∀ X ∈ P, cut < X.card → ∀ x ∈ X, x ∉ E → X.erase x ∈ P)
    (A : Finset (Finset ℕ)) (hA : A ⊆ P)
    (hac : IsAntichain (· ⊆ ·) (A : Set (Finset ℕ))) :
    ∃ B ⊆ P, IsAntichain (· ⊆ ·) (B : Set (Finset ℕ)) ∧ A.card ≤ B.card ∧
      ∀ X ∈ B, X.card ≤ cut := by
  classical
  suffices step : ∀ b (A : Finset (Finset ℕ)), A ⊆ P →
      IsAntichain (· ⊆ ·) (A : Set (Finset ℕ)) → (∀ X ∈ A, X.card ≤ b) →
      ∃ B ⊆ P, IsAntichain (· ⊆ ·) (B : Set (Finset ℕ)) ∧ A.card ≤ B.card ∧
        ∀ X ∈ B, X.card ≤ cut by
    exact step U.card A hA hac (fun X hX => card_le_card (huniv X (hA hX)))
  intro b
  induction b with
  | zero =>
    intro A hA hanti hb
    exact ⟨A,hA,hanti,le_rfl,fun X hX => (hb X hX).trans (Nat.zero_le cut)⟩
  | succ b ih =>
    intro A hA hanti hb
    by_cases stop : b + 1 ≤ cut
    · exact ⟨A,hA,hanti,le_rfl,fun X hX => (hb X hX).trans stop⟩
    let L := A.filter (fun X => X.card = b+1)
    let R := A.filter (fun X => X.card ≠ b+1)
    let T := L.biUnion (fun X => (X \ E).image (fun x => X.erase x))
    have level {X} (hx : X ∈ L) : X ∈ A ∧ X.card = b+1 := mem_filter.mp hx
    have shadow {Y} (hy : Y ∈ T) : ∃ X ∈ L, Y ⊆ X ∧ Y.card = b ∧ Y ∈ P := by
      obtain ⟨X,hX,h⟩ := mem_biUnion.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      obtain ⟨ha,hr⟩ := level hX
      exact ⟨X,hX,erase_subset _ _,by rw [card_erase_of_mem hx,hr]; omega,
        hdel X (hA ha) (by omega) x hx he⟩
    have expand : L.card ≤ T.card := by
      by_cases empty : L = ∅
      · simp [empty]
      obtain ⟨X,hX⟩ := nonempty_iff_ne_empty.mpr empty
      have hsize := card_le_card (huniv X (hA (level hX).1))
      have hlev := (level hX).2
      have hcount : L.card * (U.card-b) ≤ T.card * (U.card-b) := by
        refine card_mul_le_card_mul (fun X Y : Finset ℕ => Y ⊆ X) ?_ ?_
        · intro S hS
          have hr := (level hS).2
          have hs := card_le_card_sdiff_add_card (s := S) (t := E)
          have hinj : Set.InjOn (fun x => S.erase x) ((S \ E : Finset ℕ) : Set ℕ) :=
            S.erase_injOn.mono (fun _ hx => (mem_sdiff.mp hx).1)
          have hh : (S \ E).image (fun x => S.erase x) ⊆
              T.bipartiteAbove (fun X Y : Finset ℕ => Y ⊆ X) S := by
            intro Y hY
            obtain ⟨x,hx,rfl⟩ := mem_image.mp hY
            exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hS,mem_image_of_mem _ hx⟩,
              erase_subset _ _⟩
          have hc := card_le_card hh
          rw [card_image_of_injOn hinj] at hc
          omega
        · intro Y hY
          obtain ⟨_,_,_,hy,hyP⟩ := shadow hY
          have hh : L.bipartiteBelow (fun X Y : Finset ℕ => Y ⊆ X) Y ⊆
              (U \ Y).image (fun x => insert x Y) := by
            intro S hS
            obtain ⟨hL,hsub⟩ := mem_filter.mp hS
            obtain ⟨x,hx,heq⟩ := exists_eq_insert_iff.mpr ⟨hsub,by rw [hy,(level hL).2]⟩
            have hxS : x ∈ S := heq ▸ mem_insert_self _ _
            exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨huniv S (hA (level hL).1) hxS,hx⟩,heq⟩
          exact (card_le_card hh).trans (card_image_le.trans (by rw [card_sdiff_of_subset (huniv Y hyP),hy]))
      exact Nat.le_of_mul_le_mul_right hcount (by omega)
    have hcross {X Y} (hx : X ∈ R) (hy : Y ∈ T) : ¬ X ⊆ Y := by
      obtain ⟨S,hS,hyS,_,_⟩ := shadow hy
      have h := mem_filter.mp hx
      exact hanti h.1 (level hS).1 (by intro e; exact h.2 (e ▸ (level hS).2)) ∘
        (fun hxy => hxy.trans hyS)
    have hrank {X} (hx : X ∈ R) : X.card ≤ b := by
      have h := mem_filter.mp hx
      have := hb X h.1
      omega
    have hanti' : IsAntichain (· ⊆ ·) ((R ∪ T : Finset _) : Set (Finset ℕ)) := by
      intro X hx Y hy hne hxy
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact hanti (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne hxy
      · exact hcross hx hy hxy
      · obtain ⟨_,_,_,he,_⟩ := shadow hx
        exact hne (eq_of_subset_of_card_le hxy (he ▸ hrank hy))
      · obtain ⟨_,_,_,he,_⟩ := shadow hx
        obtain ⟨_,_,_,hf,_⟩ := shadow hy
        exact hne (eq_of_subset_of_card_le hxy (by omega))
    have sub : R ∪ T ⊆ P := by
      intro X hx
      rcases mem_union.mp hx with h|h
      · exact hA (mem_filter.mp h).1
      · obtain ⟨_,_,_,_,hh⟩ := shadow h
        exact hh
    obtain ⟨B,subB,antB,szB,bnd⟩ := ih _ sub hanti' (by
      intro X hx
      rcases mem_union.mp hx with h|h
      · exact hrank h
      · obtain ⟨_,_,_,hh,_⟩ := shadow h
        exact hh.le)
    refine ⟨B,subB,antB,?_,bnd⟩
    have hd : Disjoint R T := disjoint_left.mpr (fun _ hx hy => hcross hx hy (Subset.rfl))
    rw [card_union_of_disjoint hd] at szB
    have partition : L.card + R.card = A.card := card_filter_add_card_filter_not _
    omega

private theorem is_mem {n : ℕ} {X : Finset ℕ} : X ∈ ideals n ↔ IsIdeal n X := by
  classical
  simp only [ideals, mem_filter, mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

private theorem complement_family (V : Finset ℕ) (A : Finset (Finset ℕ))
    (sub : ∀ X ∈ A, X ⊆ V) (ant : IsAntichain (· ⊆ ·) (A : Set (Finset ℕ))) :
    IsAntichain (· ⊆ ·) ((A.image fun X => V \ X : Finset _) : Set (Finset ℕ)) ∧
      (A.image fun X => V \ X).card = A.card := by
  classical
  constructor
  · intro X hx Y hy hne hxy
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
    exact ant hT hS (by rintro rfl; exact hne rfl)
      ((sdiff_subset_sdiff_iff_subset (sub S hS) (sub T hT)).mp hxy)
  · apply card_image_of_injOn
    intro S hS T hT he
    simpa only [Finset.sdiff_sdiff_eq_self (sub S hS),Finset.sdiff_sdiff_eq_self (sub T hT)]
      using congrArg (fun X => V \ X) he

/-- Every antichain can be compressed below the upper cutoff by deleting
maximal divisibility elements strictly above n/2. -/
theorem upper_compression (n : ℕ) (A : Finset (Finset ℕ)) (sub : A ⊆ ideals n)
    (ant : IsAntichain (· ⊆ ·) (A : Set (Finset ℕ))) :
    ∃ B ⊆ ideals n, IsAntichain (· ⊆ ·) (B : Set (Finset ℕ)) ∧ A.card ≤ B.card ∧
      ∀ X ∈ B, X.card ≤ (n + n/2)/2 := by
  classical
  apply compress (ideals n) (Icc 1 n) (Icc 1 (n/2)) _ (fun _ h => (is_mem.mp h).1) _ _ A sub ant
  · simp only [Nat.card_Icc]; omega
  · intro X hX _ x hx hxE
    obtain ⟨bound,closed⟩ := is_mem.mp hX
    apply is_mem.mpr
    refine ⟨(erase_subset _ _).trans bound,?_⟩
    intro y hy d hd
    obtain ⟨hne,hyX⟩ := mem_erase.mp hy
    apply mem_erase.mpr
    refine ⟨?_,closed y hyX d hd⟩
    intro eq
    subst d
    have hx1 := (mem_Icc.mp (bound hx)).1
    have hyb := mem_Icc.mp (bound hyX)
    have hlarge : n / 2 < x := by
      by_contra! le
      exact hxE (mem_Icc.mpr ⟨hx1,le⟩)
    obtain ⟨a,ha⟩ := hd
    have ha2 : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    have h2 := Nat.mul_le_mul_left x ha2
    omega

private theorem central_suffices : (∀ n : ℕ, ∀ A : Finset (Finset ℕ), A ⊆ ideals n →
    IsAntichain (· ⊆ ·) (A : Set (Finset ℕ)) →
    (∀ X ∈ A, min ((n + n/2)/2) ((((Icc 2 n).filter Nat.Prime).card + 3)/2) ≤ X.card ∧
      X.card ≤ (n + n/2)/2) →
    ∃ k : ℕ, A.card ≤ ((ideals n).filter (fun X => X.card = k)).card) → type_of% @OMA.S_mo_455518.main := by
  classical
  intro residual n A sub ant
  let V := Icc 1 n
  let W := Icc 2 n
  let primes := W.filter Nat.Prime
  let hi := (n + n/2)/2
  let lo := min hi ((primes.card+3)/2)
  have cardV : V.card = n := by simp [V,Nat.card_Icc]
  have cardW : W.card = n-1 := by simp [W,Nat.card_Icc]
  have primeSub : primes ⊆ W := filter_subset _ _
  have qle := card_le_card primeSub
  have loHi : lo ≤ hi := min_le_left _ _
  have hiN : hi ≤ n := by dsimp [hi]; omega
  obtain ⟨B,hB,antB,growB,bound⟩ := upper_compression n A sub ant
  by_cases zero : ∅ ∈ B
  · have bsub : B ⊆ {∅} := by
      intro X hX
      rw [mem_singleton]
      by_contra ne
      exact antB zero hX (Ne.symm ne) (empty_subset X)
    have hc := card_le_card bsub
    have h0 : (∅ : Finset ℕ) ∈ (ideals n).filter (fun X => X.card = 0) := by
      exact mem_filter.mpr ⟨is_mem.mpr ⟨empty_subset _,by simp⟩,rfl⟩
    exact ⟨0, by have := card_pos.mpr ⟨_,h0⟩; simp at hc; omega⟩
  let P := (ideals n).filter (fun X => X.Nonempty ∧ X.card ≤ hi)
  let Q := P.image (fun X => V \ X)
  have inP {X} (hX : X ∈ P) : IsIdeal n X ∧ X.Nonempty ∧ X.card ≤ hi := by
    obtain ⟨hm,hs⟩ := mem_filter.mp hX
    exact ⟨is_mem.mp hm,hs⟩
  have hasOne {X} (hX : X ∈ P) : 1 ∈ X := by
    obtain ⟨_,hn,_⟩ := inP hX
    obtain ⟨x,hx⟩ := hn
    exact (inP hX).1.2 x hx 1 (one_dvd x)
  have inW : ∀ X ∈ Q, X ⊆ W := by
    intro X hX x hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    obtain ⟨hv,ha⟩ := mem_sdiff.mp hx
    have h1 := hasOne hY
    have hne : x ≠ 1 := by rintro rfl; exact ha h1
    obtain ⟨hl,hu⟩ := mem_Icc.mp hv
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have BP : B ⊆ P := by
    intro X hx
    exact mem_filter.mpr ⟨hB hx,nonempty_iff_ne_empty.mpr (by rintro rfl; exact zero hx),bound X hx⟩
  have compB := complement_family V B (fun X hx => (inP (BP hx)).1.1) antB
  have hcut : W.card + (W \ primes).card ≤ 2 * (n-lo) + 1 := by
    rw [card_sdiff_of_subset primeSub,cardW]
    have h := min_le_right hi ((primes.card+3)/2)
    change lo ≤ _ at h
    omega
  have hdel : ∀ X ∈ Q, n-lo < X.card → ∀ x ∈ X, x ∉ W \ primes → X.erase x ∈ Q := by
    intro X hX htop x hx hxE
    have hw := inW X hX hx
    have hp : x ∈ primes := by
      by_contra ne
      exact hxE (mem_sdiff.mpr ⟨hw,ne⟩)
    have prime := (mem_filter.mp hp).2
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    obtain ⟨ideal,hn,hbound⟩ := inP hY
    obtain ⟨xV,xY⟩ := mem_sdiff.mp hx
    have cardY := card_le_card ideal.1
    have cy : (V \ Y).card = n-Y.card := (card_sdiff_of_subset ideal.1).trans (by rw [cardV])
    have hnew : insert x Y ∈ P := by
      apply mem_filter.mpr
      refine ⟨is_mem.mpr ⟨insert_subset xV ideal.1,?_⟩,insert_nonempty _ _,?_⟩
      · intro y hy d hd
        rcases mem_insert.mp hy with rfl|hy
        · rcases (Nat.dvd_prime prime).mp hd with rfl|rfl
          · exact mem_insert_of_mem (hasOne hY)
          · exact mem_insert_self _ _
        · exact mem_insert_of_mem (ideal.2 y hy d hd)
      · rw [card_insert_of_notMem xY]
        omega
    exact mem_image.mpr ⟨_,hnew,sdiff_insert _ _ _⟩
  obtain ⟨C,subC,antC,growC,capC⟩ := compress Q W (W \ primes) (n-lo) inW hcut hdel
    (B.image fun X => V \ X) (image_subset_image BP) compB.1
  have cv : ∀ X ∈ C, X ⊆ V := by
    intro X hx
    obtain ⟨Y,_,rfl⟩ := mem_image.mp (subC hx)
    exact sdiff_subset
  have compC := complement_family V C cv antC
  have src {X} (hx : X ∈ C) : V \ X ∈ P := by
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp (subC hx)
    rw [Finset.sdiff_sdiff_eq_self (inP hy).1.1]
    exact hy
  obtain ⟨k,hk⟩ := residual n (C.image fun X => V \ X) (by
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (src hy)).1) compC.1 (by
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    refine ⟨?_,(inP (src hy)).2.2⟩
    change lo ≤ (V \ Y).card
    rw [card_sdiff_of_subset (cv Y hy),cardV]
    have := capC Y hy
    omega)
  rw [compC.2] at hk
  rw [compB.2] at growC
  exact ⟨k,growB.trans (growC.trans hk)⟩

/-- Compress a central antichain to two consecutive central ranks. -/
def H1 : Prop := ∀ n : ℕ, ∀ A : Finset (Finset ℕ), A ⊆ ideals n →
    IsAntichain (· ⊆ ·) (A : Set (Finset ℕ)) →
    (∀ X ∈ A, min ((n + n/2)/2) ((((Icc 2 n).filter Nat.Prime).card + 3)/2) ≤ X.card ∧
      X.card ≤ (n + n/2)/2) →
    ∃ j : ℕ, min ((n + n/2)/2) ((((Icc 2 n).filter Nat.Prime).card + 3)/2) ≤ j ∧
      j ≤ (n+n/2)/2 ∧ ∃ B ⊆ ideals n, IsAntichain (· ⊆ ·) (B : Set (Finset ℕ)) ∧
        A.card ≤ B.card ∧ ∀ X ∈ B, X.card = j ∨ (X.card = j+1 ∧ j+1 ≤ (n+n/2)/2)

/-- Bound the largest antichain with a prescribed lower slice F and all
compatible members of the next central rank. -/
def H2 : Prop := ∀ n j : ℕ,
    min ((n + n/2)/2) ((((Icc 2 n).filter Nat.Prime).card + 3)/2) ≤ j →
    j ≤ (n+n/2)/2 → ∀ F : Finset (Finset ℕ), F ⊆ ideals n → (∀ X ∈ F, X.card = j) →
    ∃ k : ℕ, F.card + ((ideals n).filter (fun Y => Y.card = j+1 ∧ j+1 ≤ (n+n/2)/2 ∧
      ∀ X ∈ F, ¬ X ⊆ Y)).card ≤ ((ideals n).filter (fun X => X.card = k)).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_455518.main := by
  classical
  intro one two
  apply central_suffices
  intro n A hA anti band
  obtain ⟨j,hlo,hhi,B,subB,antB,hsize,levels⟩ := one n A hA anti band
  let F := B.filter (fun X => X.card = j)
  obtain ⟨k,hk⟩ := two n j hlo hhi F (fun _ h => subB (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨k,hsize.trans (le_trans ?_ hk)⟩
  have partition := card_filter_add_card_filter_not (s := B) (fun X => X.card = j)
  have hinc : B.filter (fun X => X.card ≠ j) ⊆ (ideals n).filter (fun Y => Y.card = j+1 ∧
      j+1 ≤ (n+n/2)/2 ∧ ∀ X ∈ F, ¬ X ⊆ Y) := by
    intro Y hy
    obtain ⟨hb,hn⟩ := mem_filter.mp hy
    obtain ⟨hY,hj⟩ := (levels Y hb).resolve_left hn
    refine mem_filter.mpr ⟨subB hb,hY,hj,?_⟩
    intro X hx
    obtain ⟨hbX,hjX⟩ := mem_filter.mp hx
    exact antB hbX hb (by rintro rfl; exact hn hjX)
  change F.card + _ = _ at partition
  rw [← partition]
  exact Nat.add_le_add_left (card_le_card hinc) _

end OMA.R_mo_455518_R1
