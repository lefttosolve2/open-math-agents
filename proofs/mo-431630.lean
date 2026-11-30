import OMAStatements.S_mo_431630

namespace MO431630

private abbrev Word := List (Bool × ℕ)

private def Good (S : Set Word) : Prop :=
  ∀ p : Word, {n : ℕ | ∃ w : Word, p ++ (false, n) :: w ∈ S}.Finite

private lemma good_empty : Good ∅ := by
  intro p
  simp

private lemma good_union {S T : Set Word} (hS : Good S) (hT : Good T) : Good (S ∪ T) := by
  intro p
  have hsub :
      {n : ℕ | ∃ w : Word, p ++ (false, n) :: w ∈ S ∪ T} ⊆
        {n : ℕ | ∃ w : Word, p ++ (false, n) :: w ∈ S} ∪
        {n : ℕ | ∃ w : Word, p ++ (false, n) :: w ∈ T} := by
    intro n ⟨w, hw⟩
    rcases hw with hw | hw
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨w, hw⟩
  exact ((hS p).union (hT p)).subset hsub

private lemma good_singleton_nil : Good ({[]} : Set Word) := by
  intro p
  have hempty : {n : ℕ | ∃ w : Word, p ++ (false, n) :: w ∈ ({[]} : Set Word)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro w h
    have hlen := congrArg List.length h
    simp at hlen
  rw [hempty]
  exact Set.finite_empty

private lemma good_iff (S : Set Word) :
    Good S ↔
      {n : ℕ | ∃ w : Word, (false, n) :: w ∈ S}.Finite ∧
      ∀ (b : Bool) (n : ℕ), Good {w : Word | (b, n) :: w ∈ S} := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h []
    · intro b n p
      simpa [List.cons_append] using h ((b, n) :: p)
  · rintro ⟨h0, hcons⟩ p
    cases p with
    | nil => simpa using h0
    | cons hd tl => simpa [List.cons_append] using hcons hd.1 hd.2 tl

private def GoodProd (T : Set (ℕ × Word)) : Prop :=
  {n : ℕ | ∃ w : Word, (n, w) ∈ T}.Finite ∧ ∀ n : ℕ, Good {w : Word | (n, w) ∈ T}

private def GoodBox (T : Set (ℕ × Word)) : Prop :=
  ∀ n : ℕ, Good {w : Word | (n, w) ∈ T}

private def phiProdFun : ℕ × Word → Word
  | (0, []) => []
  | (0, (true, m) :: w) => (true, m) :: w
  | (0, (false, m) :: w) => (false, 2 * m) :: w
  | (k + 1, w) => (false, 2 * k + 1) :: w

private def psiProdFun : Word → ℕ × Word
  | [] => (0, [])
  | (true, m) :: w => (0, (true, m) :: w)
  | (false, r) :: w =>
      if r % 2 = 0 then (0, (false, r / 2) :: w) else (r / 2 + 1, w)

private def phiProd : (ℕ × Word) ≃ Word where
  toFun := phiProdFun
  invFun := psiProdFun
  left_inv x := by
    rcases x with ⟨n, w⟩
    cases n with
    | zero =>
      cases w with
      | nil => rfl
      | cons hd tl =>
        rcases hd with ⟨b, m⟩
        cases b with
        | true => rfl
        | false =>
          simp only [phiProdFun, psiProdFun]
          have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * m) / 2 = m := by omega
          simp [h1, h2]
    | succ k =>
      simp only [phiProdFun, psiProdFun]
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [h2]
  right_inv y := by
    cases y with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨b, r⟩
      cases b with
      | true => rfl
      | false =>
        simp only [psiProdFun]
        by_cases h : r % 2 = 0
        · simp only [h, ↓reduceIte, phiProdFun]
          have h2 : 2 * (r / 2) = r := by omega
          rw [h2]
        · simp only [h, ↓reduceIte, phiProdFun]
          have h2 : 2 * (r / 2) + 1 = r := by omega
          rw [h2]

private def phiBoxFun : ℕ × Word → Word
  | (0, []) => []
  | (0, (false, m) :: w) => (false, m) :: w
  | (0, (true, m) :: w) => (true, 2 * m) :: w
  | (k + 1, w) => (true, 2 * k + 1) :: w

private def psiBoxFun : Word → ℕ × Word
  | [] => (0, [])
  | (false, m) :: w => (0, (false, m) :: w)
  | (true, r) :: w =>
      if r % 2 = 0 then (0, (true, r / 2) :: w) else (r / 2 + 1, w)

private def phiBox : (ℕ × Word) ≃ Word where
  toFun := phiBoxFun
  invFun := psiBoxFun
  left_inv x := by
    rcases x with ⟨n, w⟩
    cases n with
    | zero =>
      cases w with
      | nil => rfl
      | cons hd tl =>
        rcases hd with ⟨b, m⟩
        cases b with
        | false => rfl
        | true =>
          simp only [phiBoxFun, psiBoxFun]
          have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * m) / 2 = m := by omega
          simp [h1, h2]
    | succ k =>
      simp only [phiBoxFun, psiBoxFun]
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [h2]
  right_inv y := by
    cases y with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨b, r⟩
      cases b with
      | false => rfl
      | true =>
        simp only [psiBoxFun]
        by_cases h : r % 2 = 0
        · simp only [h, ↓reduceIte, phiBoxFun]
          have h2 : 2 * (r / 2) = r := by omega
          rw [h2]
        · simp only [h, ↓reduceIte, phiBoxFun]
          have h2 : 2 * (r / 2) + 1 = r := by omega
          rw [h2]

private lemma finite_even_odd_iff (E : Set ℕ) :
    E.Finite ↔ {m : ℕ | 2 * m ∈ E}.Finite ∧ {k : ℕ | 2 * k + 1 ∈ E}.Finite := by
  constructor
  · intro hE
    refine ⟨?_, ?_⟩
    · refine hE.preimage ?_
      intro a _ b _ hab
      change 2 * a = 2 * b at hab
      omega
    · refine hE.preimage ?_
      intro a _ b _ hab
      change 2 * a + 1 = 2 * b + 1 at hab
      omega
  · rintro ⟨h1, h2⟩
    have hsub : E ⊆ (fun m => 2 * m) '' {m : ℕ | 2 * m ∈ E} ∪
        (fun k => 2 * k + 1) '' {k : ℕ | 2 * k + 1 ∈ E} := by
      intro r hr
      by_cases h : r % 2 = 0
      · refine Or.inl ⟨r / 2, ?_, ?_⟩
        · change 2 * (r / 2) ∈ E
          have h2r : 2 * (r / 2) = r := by omega
          rwa [h2r]
        · change 2 * (r / 2) = r
          omega
      · refine Or.inr ⟨r / 2, ?_, ?_⟩
        · change 2 * (r / 2) + 1 ∈ E
          have h2r : 2 * (r / 2) + 1 = r := by omega
          rwa [h2r]
        · change 2 * (r / 2) + 1 = r
          omega
    exact ((h1.image _).union (h2.image _)).subset hsub

private lemma finite_nat_iff_succ (A : Set ℕ) :
    A.Finite ↔ {k : ℕ | k + 1 ∈ A}.Finite := by
  constructor
  · intro hA
    refine hA.preimage ?_
    intro a _ b _ hab
    change a + 1 = b + 1 at hab
    omega
  · intro hsucc
    have hsub : A ⊆ {0} ∪ (fun k => k + 1) '' {k : ℕ | k + 1 ∈ A} := by
      intro n hn
      cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k, hn, rfl⟩
    exact ((Set.finite_singleton 0).union (hsucc.image _)).subset hsub

private lemma good_preimage_phiProd_symm (T : Set (ℕ × Word)) :
    Good (phiProd.symm ⁻¹' T) ↔ GoodProd T := by
  rw [good_iff, GoodProd]
  have hEven : ∀ m : ℕ, {w : Word | (false, 2 * m) :: w ∈ phiProd.symm ⁻¹' T} =
      {w : Word | (0, (false, m) :: w) ∈ T} := by
    intro m
    ext w
    change psiProdFun ((false, 2 * m) :: w) ∈ T ↔ _
    simp only [psiProdFun]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m) / 2 = m := by omega
    simp [h1, h2]
  have hOdd : ∀ k : ℕ, {w : Word | (false, 2 * k + 1) :: w ∈ phiProd.symm ⁻¹' T} =
      {w : Word | (k + 1, w) ∈ T} := by
    intro k
    ext w
    change psiProdFun ((false, 2 * k + 1) :: w) ∈ T ↔ _
    simp only [psiProdFun]
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h2]
  have hTrue : ∀ m : ℕ, {w : Word | (true, m) :: w ∈ phiProd.symm ⁻¹' T} =
      {w : Word | (0, (true, m) :: w) ∈ T} := by
    intro m
    ext w
    rfl
  have hEvenSet :
      {m : ℕ | 2 * m ∈ {r : ℕ | ∃ w : Word, (false, r) :: w ∈ phiProd.symm ⁻¹' T}} =
      {m : ℕ | ∃ w : Word, (0, (false, m) :: w) ∈ T} := by
    ext m
    change (∃ w : Word, w ∈ {w : Word | (false, 2 * m) :: w ∈ phiProd.symm ⁻¹' T}) ↔
      (∃ w : Word, w ∈ {w : Word | (0, (false, m) :: w) ∈ T})
    rw [hEven m]
  have hOddSet :
      {k : ℕ | 2 * k + 1 ∈ {r : ℕ | ∃ w : Word, (false, r) :: w ∈ phiProd.symm ⁻¹' T}} =
      {k : ℕ | ∃ w : Word, (k + 1, w) ∈ T} := by
    ext k
    change (∃ w : Word, w ∈ {w : Word | (false, 2 * k + 1) :: w ∈ phiProd.symm ⁻¹' T}) ↔
      (∃ w : Word, w ∈ {w : Word | (k + 1, w) ∈ T})
    rw [hOdd k]
  have hFin :
      {r : ℕ | ∃ w : Word, (false, r) :: w ∈ phiProd.symm ⁻¹' T}.Finite ↔
        {m : ℕ | ∃ w : Word, (0, (false, m) :: w) ∈ T}.Finite ∧
        {k : ℕ | ∃ w : Word, (k + 1, w) ∈ T}.Finite := by
    rw [finite_even_odd_iff, hEvenSet, hOddSet]
  have hFinR :
      {n : ℕ | ∃ w : Word, (n, w) ∈ T}.Finite ↔ {k : ℕ | ∃ w : Word, (k + 1, w) ∈ T}.Finite :=
    finite_nat_iff_succ {n : ℕ | ∃ w : Word, (n, w) ∈ T}
  rw [hFin, hFinR]
  constructor
  · rintro ⟨⟨hfin0, hfinsucc⟩, hcons⟩
    refine ⟨hfinsucc, ?_⟩
    intro n
    cases n with
    | zero =>
      rw [good_iff]
      refine ⟨hfin0, ?_⟩
      intro b m
      cases b with
      | true =>
        change Good {w : Word | (0, (true, m) :: w) ∈ T}
        rw [← hTrue m]
        exact hcons true m
      | false =>
        change Good {w : Word | (0, (false, m) :: w) ∈ T}
        rw [← hEven m]
        exact hcons false (2 * m)
    | succ k =>
      rw [← hOdd k]
      exact hcons false (2 * k + 1)
  · rintro ⟨hfinsucc, hgood⟩
    have h0 := (good_iff {w : Word | (0, w) ∈ T}).mp (hgood 0)
    refine ⟨⟨h0.1, hfinsucc⟩, ?_⟩
    intro b r
    cases b with
    | true =>
      rw [hTrue r]
      exact h0.2 true r
    | false =>
      by_cases hr : r % 2 = 0
      · have h2r : 2 * (r / 2) = r := by omega
        rw [← h2r, hEven (r / 2)]
        exact h0.2 false (r / 2)
      · have h2r : 2 * (r / 2) + 1 = r := by omega
        rw [← h2r, hOdd (r / 2)]
        exact hgood (r / 2 + 1)

private lemma good_preimage_phiBox_symm (T : Set (ℕ × Word)) :
    Good (phiBox.symm ⁻¹' T) ↔ GoodBox T := by
  rw [good_iff, GoodBox]
  have hFalse : ∀ m : ℕ, {w : Word | (false, m) :: w ∈ phiBox.symm ⁻¹' T} =
      {w : Word | (0, (false, m) :: w) ∈ T} := by
    intro m
    ext w
    rfl
  have hEven : ∀ m : ℕ, {w : Word | (true, 2 * m) :: w ∈ phiBox.symm ⁻¹' T} =
      {w : Word | (0, (true, m) :: w) ∈ T} := by
    intro m
    ext w
    change psiBoxFun ((true, 2 * m) :: w) ∈ T ↔ _
    simp only [psiBoxFun]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m) / 2 = m := by omega
    simp [h1, h2]
  have hOdd : ∀ k : ℕ, {w : Word | (true, 2 * k + 1) :: w ∈ phiBox.symm ⁻¹' T} =
      {w : Word | (k + 1, w) ∈ T} := by
    intro k
    ext w
    change psiBoxFun ((true, 2 * k + 1) :: w) ∈ T ↔ _
    simp only [psiBoxFun]
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h2]
  constructor
  · rintro ⟨hfin, hcons⟩ n
    cases n with
    | zero =>
      rw [good_iff]
      refine ⟨hfin, ?_⟩
      intro b m
      cases b with
      | false =>
        change Good {w : Word | (0, (false, m) :: w) ∈ T}
        rw [← hFalse m]
        exact hcons false m
      | true =>
        change Good {w : Word | (0, (true, m) :: w) ∈ T}
        rw [← hEven m]
        exact hcons true (2 * m)
    | succ k =>
      rw [← hOdd k]
      exact hcons true (2 * k + 1)
  · intro hgood
    have h0 := (good_iff {w : Word | (0, w) ∈ T}).mp (hgood 0)
    refine ⟨h0.1, ?_⟩
    intro b r
    cases b with
    | false =>
      rw [hFalse r]
      exact h0.2 false r
    | true =>
      by_cases hr : r % 2 = 0
      · have h2r : 2 * (r / 2) = r := by omega
        rw [← h2r, hEven (r / 2)]
        exact h0.2 true (r / 2)
      · have h2r : 2 * (r / 2) + 1 = r := by omega
        rw [← h2r, hOdd (r / 2)]
        exact hgood (r / 2 + 1)

private def cyl {α : Type} (S : Set α) (g : α → Bool) : Set (α → Bool) :=
  {f | ∀ a ∈ S, f a = g a}

private abbrev cylTop {α : Type} (P : Set α → Prop) : TopologicalSpace (α → Bool) :=
  TopologicalSpace.generateFrom
    {U : Set (α → Bool) | ∃ S : Set α, P S ∧ ∃ g : α → Bool, U = cyl S g}

private lemma isOpen_cyl {α : Type} {P : Set α → Prop} {S : Set α} (hS : P S) (g : α → Bool) :
    @IsOpen _ (cylTop P) (cyl S g) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨S, hS, g, rfl⟩

private lemma isOpen_cylTop_good_basis {W : Set (Word → Bool)}
    (hW : @IsOpen _ (cylTop Good) W) :
    ∀ f ∈ W, ∃ S : Set Word, Good S ∧ cyl S f ⊆ W := by
  induction hW with
  | basic U hU =>
    rcases hU with ⟨S, hS, g, rfl⟩
    intro f hf
    refine ⟨S, hS, ?_⟩
    intro f' hf' a ha
    exact (hf' a ha).trans (hf a ha)
  | univ =>
    intro f _
    exact ⟨∅, good_empty, Set.subset_univ _⟩
  | inter U V _ _ ihU ihV =>
    intro f ⟨hfU, hfV⟩
    rcases ihU f hfU with ⟨S1, hS1, hsub1⟩
    rcases ihV f hfV with ⟨S2, hS2, hsub2⟩
    refine ⟨S1 ∪ S2, good_union hS1 hS2, ?_⟩
    intro f' hf'
    refine ⟨hsub1 ?_, hsub2 ?_⟩
    · intro a ha
      exact hf' a (Or.inl ha)
    · intro a ha
      exact hf' a (Or.inr ha)
  | sUnion 𝒮 _ ih =>
    intro f ⟨U, hU, hfU⟩
    rcases ih U hU f hfU with ⟨S, hS, hsub⟩
    exact ⟨S, hS, hsub.trans (Set.subset_sUnion_of_mem hU)⟩

private def cylHomeomorph {α β : Type} {P : Set α → Prop} {Q : Set β → Prop}
    (e : α ≃ β) (hPQ : ∀ S : Set α, Q (e.symm ⁻¹' S) ↔ P S) :
    @Homeomorph (α → Bool) (β → Bool) (cylTop P) (cylTop Q) :=
  @Homeomorph.mk (α → Bool) (β → Bool) (cylTop P) (cylTop Q)
    { toFun := fun f b => f (e.symm b)
      invFun := fun g a => g (e a)
      left_inv := fun f => by
        funext a
        simp
      right_inv := fun g => by
        funext b
        simp }
    (by
      let : TopologicalSpace (α → Bool) := cylTop P
      let : TopologicalSpace (β → Bool) := cylTop Q
      rw [continuous_generateFrom_iff]
      rintro U ⟨T, hT, g, rfl⟩
      have hpre : (fun f : α → Bool => fun b => f (e.symm b)) ⁻¹' cyl T g =
          cyl (e ⁻¹' T) (fun a => g (e a)) := by
        ext f
        simp only [Set.mem_preimage, cyl, Set.mem_ofPred_eq]
        constructor
        · intro hf a ha
          simpa using hf (e a) ha
        · intro hf b hb
          have h := hf (e.symm b) (by simpa using hb)
          simpa using h
      rw [hpre]
      have hPT : P (e ⁻¹' T) := by
        rw [← hPQ (e ⁻¹' T)]
        have heq : e.symm ⁻¹' (e ⁻¹' T) = T := by
          ext b
          simp
        rwa [heq]
      exact isOpen_cyl hPT (fun a => g (e a)))
    (by
      let : TopologicalSpace (α → Bool) := cylTop P
      let : TopologicalSpace (β → Bool) := cylTop Q
      rw [continuous_generateFrom_iff]
      rintro U ⟨S, hS, f, rfl⟩
      have hpre : (fun g : β → Bool => fun a => g (e a)) ⁻¹' cyl S f =
          cyl (e.symm ⁻¹' S) (fun b => f (e.symm b)) := by
        ext g
        simp only [Set.mem_preimage, cyl, Set.mem_ofPred_eq]
        constructor
        · intro hg b hb
          simpa using hg (e.symm b) hb
        · intro hg a ha
          have h := hg (e a) (by simpa using ha)
          simpa using h
      rw [hpre]
      exact isOpen_cyl ((hPQ S).mpr hS) (fun b => f (e.symm b)))

private abbrev tX : TopologicalSpace (Word → Bool) := cylTop Good

private abbrev prodTop : TopologicalSpace (ℕ → Word → Bool) :=
  @Pi.topologicalSpace ℕ (fun _ => Word → Bool) (fun _ => tX)

private abbrev boxTop : TopologicalSpace (ℕ → Word → Bool) :=
  TopologicalSpace.generateFrom
    {s : Set (ℕ → Word → Bool) |
      ∃ U : ℕ → Set (Word → Bool), (∀ i, @IsOpen _ tX (U i)) ∧ s = Set.pi Set.univ U}

private def curryHomeomorphProd :
    @Homeomorph (ℕ × Word → Bool) (ℕ → Word → Bool) (cylTop GoodProd) prodTop :=
  @Homeomorph.mk (ℕ × Word → Bool) (ℕ → Word → Bool) (cylTop GoodProd) prodTop
    (Equiv.curry ℕ Word Bool)
    (by
      let : TopologicalSpace (Word → Bool) := tX
      let : TopologicalSpace (ℕ × Word → Bool) := cylTop GoodProd
      let : TopologicalSpace (ℕ → Word → Bool) := prodTop
      rw [continuous_pi_iff]
      intro n
      rw [continuous_generateFrom_iff]
      rintro U ⟨S, hS, g, rfl⟩
      have hpre : (fun f : ℕ × Word → Bool => fun w => f (n, w)) ⁻¹' cyl S g =
          cyl {p : ℕ × Word | p.1 = n ∧ p.2 ∈ S} (fun p => g p.2) := by
        ext f
        simp only [Set.mem_preimage, cyl, Set.mem_ofPred_eq, Prod.forall]
        constructor
        · intro hf k w ⟨hk, hw⟩
          subst hk
          exact hf w hw
        · intro hf w hw
          exact hf n w ⟨rfl, hw⟩
      change IsOpen ((fun f : ℕ × Word → Bool => fun w => f (n, w)) ⁻¹' cyl S g)
      rw [hpre]
      refine isOpen_cyl ?_ _
      refine ⟨?_, ?_⟩
      · refine (Set.finite_singleton n).subset ?_
        intro k ⟨w, hk, _⟩
        exact hk
      · intro k
        by_cases hk : k = n
        · subst hk
          simpa using hS
        · have hempty : {w : Word | k = n ∧ w ∈ S} = ∅ := by
            ext w
            simp [hk]
          simpa [hempty] using good_empty)
    (by
      let : TopologicalSpace (Word → Bool) := tX
      let : TopologicalSpace (ℕ × Word → Bool) := cylTop GoodProd
      let : TopologicalSpace (ℕ → Word → Bool) := prodTop
      rw [continuous_generateFrom_iff]
      rintro U ⟨T, ⟨hfin, hgood⟩, g, rfl⟩
      let F : Set ℕ := {n : ℕ | ∃ w : Word, (n, w) ∈ T}
      have hpre : (Equiv.curry ℕ Word Bool).symm ⁻¹' cyl T g =
          ⋂ n ∈ F, (fun h : ℕ → Word → Bool => h n) ⁻¹'
            cyl {w : Word | (n, w) ∈ T} (fun w => g (n, w)) := by
        ext h
        simp only [Set.mem_preimage, cyl, Set.mem_ofPred_eq, Set.mem_iInter, Prod.forall]
        constructor
        · intro hh n _ w hw
          exact hh n w hw
        · intro hh n w hw
          exact hh n ⟨w, hw⟩ w hw
      change IsOpen ((Equiv.curry ℕ Word Bool).symm ⁻¹' cyl T g)
      rw [hpre]
      refine hfin.isOpen_biInter ?_
      intro n _
      exact (isOpen_cyl (hgood n) (fun w => g (n, w))).preimage (continuous_apply n))

private def curryHomeomorphBox :
    @Homeomorph (ℕ × Word → Bool) (ℕ → Word → Bool) (cylTop GoodBox) boxTop :=
  @Homeomorph.mk (ℕ × Word → Bool) (ℕ → Word → Bool) (cylTop GoodBox) boxTop
    (Equiv.curry ℕ Word Bool)
    (by
      let : TopologicalSpace (ℕ × Word → Bool) := cylTop GoodBox
      let : TopologicalSpace (ℕ → Word → Bool) := boxTop
      rw [continuous_generateFrom_iff]
      rintro s ⟨U, hU, rfl⟩
      rw [isOpen_iff_forall_mem_open]
      intro f hf
      have hchoose : ∀ n : ℕ, ∃ S : Set Word, Good S ∧ cyl S (fun w => f (n, w)) ⊆ U n := by
        intro n
        exact isOpen_cylTop_good_basis (hU n) (fun w => f (n, w)) (hf n (Set.mem_univ n))
      choose S hSgood hSsub using hchoose
      let T : Set (ℕ × Word) := {p : ℕ × Word | p.2 ∈ S p.1}
      refine ⟨cyl T f, ?_, ?_, ?_⟩
      · intro f' hf' n _
        refine hSsub n ?_
        intro w hw
        exact hf' (n, w) hw
      · refine isOpen_cyl ?_ f
        intro n
        exact hSgood n
      · intro p _
        rfl)
    (by
      let : TopologicalSpace (ℕ × Word → Bool) := cylTop GoodBox
      let : TopologicalSpace (ℕ → Word → Bool) := boxTop
      rw [continuous_generateFrom_iff]
      rintro U ⟨T, hgood, g, rfl⟩
      refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
      refine ⟨fun n => cyl {w : Word | (n, w) ∈ T} (fun w => g (n, w)), ?_, ?_⟩
      · intro n
        exact isOpen_cyl (hgood n) (fun w => g (n, w))
      · ext h
        simp only [Set.mem_preimage, cyl, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
          forall_true_left, Prod.forall]
        rfl)

private lemma tX_ne_top : tX ≠ ⊤ := by
  intro htop
  let tInd : TopologicalSpace (Word → Bool) := {
    IsOpen := fun s => s = ∅ ∨ s = Set.univ
    isOpen_univ := Or.inr rfl
    isOpen_inter := by
      rintro s t (rfl | rfl) (rfl | rfl) <;> simp
    isOpen_sUnion := by
      intro S hS
      by_cases h : Set.univ ∈ S
      · exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem h))
      · refine Or.inl (Set.sUnion_eq_empty.mpr ?_)
        intro s hs
        exact (hS s hs).resolve_right (fun heq => h (heq ▸ hs))
  }
  let U0 : Set (Word → Bool) := cyl {[]} (fun _ => true)
  have hopen : @IsOpen _ tX U0 := isOpen_cyl good_singleton_nil (fun _ => true)
  have hle : tInd ≤ tX := htop ▸ le_top
  have hopenInd : U0 = ∅ ∨ U0 = Set.univ := hle U0 hopen
  rcases hopenInd with hempty | huniv
  · have hmem : (fun _ : Word => true) ∈ U0 := by
      intro a _
      rfl
    rw [hempty] at hmem
    exact hmem
  · have hmem : (fun _ : Word => false) ∈ U0 := by
      rw [huniv]
      trivial
    have hcontra : false = true := hmem [] rfl
    exact Bool.false_ne_true hcontra

private def mainHomeomorph :
    @Homeomorph (ℕ → Word → Bool) (ℕ → Word → Bool) prodTop boxTop :=
  @Homeomorph.trans _ _ _ prodTop (cylTop GoodProd) boxTop
    (@Homeomorph.symm _ _ (cylTop GoodProd) prodTop curryHomeomorphProd)
    (@Homeomorph.trans _ _ _ (cylTop GoodProd) (cylTop Good) boxTop
      (cylHomeomorph phiProd good_preimage_phiProd_symm)
      (@Homeomorph.trans _ _ _ (cylTop Good) (cylTop GoodBox) boxTop
        (@Homeomorph.symm _ _ (cylTop GoodBox) (cylTop Good)
          (cylHomeomorph phiBox good_preimage_phiBox_symm))
        curryHomeomorphBox))

end MO431630

theorem OMA.solution : type_of% @OMA.S_mo_431630.main := by
  refine ⟨List (Bool × ℕ) → Bool, ℕ, MO431630.tX, inferInstance, MO431630.tX_ne_top, ?_⟩
  exact ⟨MO431630.mainHomeomorph⟩
