import OMAStatements.S_mo_405567

namespace OMA.Proof_mo_405567

open OMA.S_mo_405567 FirstOrder.Language

-- =============================================================================
-- Section 1: Formula DSL over `LSet`
-- =============================================================================

private abbrev BF (n : ℕ) := LSet.BoundedFormula Empty n

private def fImp {n : ℕ} (φ ψ : BF n) : BF n := BoundedFormula.imp φ ψ
private def fIff {n : ℕ} (φ ψ : BF n) : BF n := BoundedFormula.iff φ ψ

private def fMem {n : ℕ} (i j : Fin n) : BF n :=
  BoundedFormula.rel SetRel.mem ![Term.var (Sum.inr i), Term.var (Sum.inr j)]

private def fEq {n : ℕ} (i j : Fin n) : BF n :=
  BoundedFormula.equal (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

private def fSub {n : ℕ} (i j : Fin n) : BF n :=
  (fImp (fMem (Fin.last n) i.castSucc) (fMem (Fin.last n) j.castSucc)).all

private def fSing {n : ℕ} (a s : Fin n) : BF n :=
  (fIff (fMem (Fin.last n) s.castSucc) (fEq (Fin.last n) a.castSucc)).all

private def fPair {n : ℕ} (a b p : Fin n) : BF n :=
  (fIff (fMem (Fin.last n) p.castSucc)
    (fEq (Fin.last n) a.castSucc ⊔ fEq (Fin.last n) b.castSucc)).all

private def fKPair {n : ℕ} (a b p : Fin n) : BF n :=
  ((fSing a.castSucc.castSucc (Fin.last n).castSucc ⊓
    fPair a.castSucc.castSucc b.castSucc.castSucc (Fin.last (n + 1))) ⊓
   fPair (Fin.last n).castSucc (Fin.last (n + 1)) p.castSucc.castSucc).ex.ex

private def fRel {n : ℕ} (R a b : Fin n) : BF n :=
  (fMem (Fin.last n) R.castSucc ⊓ fKPair a.castSucc b.castSucc (Fin.last n)).ex

private def fDom {n : ℕ} (f x : Fin n) : BF n :=
  (fRel f.castSucc x.castSucc (Fin.last n)).ex

private def fIsTrans {n : ℕ} (i : Fin n) : BF n :=
  (fImp (fMem (Fin.last (n + 1)) (Fin.last n).castSucc)
    (fImp (fMem (Fin.last n).castSucc i.castSucc.castSucc)
      (fMem (Fin.last (n + 1)) i.castSucc.castSucc))).all.all

private def fIsOrd {n : ℕ} (i : Fin n) : BF n :=
  fIsTrans i ⊓
  (fImp (fMem (Fin.last n) i.castSucc) (fIsTrans (Fin.last n))).all ⊓
  (fImp (fMem (Fin.last n).castSucc i.castSucc.castSucc)
    (fImp (fMem (Fin.last (n + 1)) i.castSucc.castSucc)
      (fMem (Fin.last n).castSucc (Fin.last (n + 1)) ⊔
        fEq (Fin.last n).castSucc (Fin.last (n + 1)) ⊔
        fMem (Fin.last (n + 1)) (Fin.last n).castSucc))).all.all

private def fIsFn {n : ℕ} (f L' : Fin n) : BF n :=
  ((fImp (fMem (Fin.last n) f.castSucc)
      (fMem (Fin.last (n + 1)).castSucc L'.castSucc.castSucc.castSucc ⊓
        fKPair (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
          (Fin.last n).castSucc.castSucc).ex.ex).all) ⊓
  ((fImp (fRel f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc)
    (fImp (fRel f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))
      (fEq (Fin.last (n + 1)).castSucc (Fin.last (n + 2))))).all.all.all)

private def fIsApprox {n : ℕ} (L' R f : Fin n) : BF n :=
  fIsFn f L' ⊓
  ((fImp (fDom f.castSucc.castSucc (Fin.last n).castSucc)
    (fImp (fMem (Fin.last (n + 1)) L'.castSucc.castSucc)
      (fImp (fRel R.castSucc.castSucc (Fin.last (n + 1)) (Fin.last n).castSucc)
        (fDom f.castSucc.castSucc (Fin.last (n + 1)))))).all.all) ⊓
  ((fImp (fRel f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)))
    ((fIff (fMem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc)
      (fMem (Fin.last (n + 3)) L'.castSucc.castSucc.castSucc.castSucc ⊓
        fRel R.castSucc.castSucc.castSucc.castSucc (Fin.last (n + 3))
          (Fin.last n).castSucc.castSucc.castSucc ⊓
        fRel f.castSucc.castSucc.castSucc.castSucc (Fin.last (n + 3))
          (Fin.last (n + 2)).castSucc).ex).all)).all.all)

section RealizeLemmas

variable {M : Type*} [LSet.Structure M]

@[simp]
private lemma realize_fImp {n : ℕ} (φ ψ : BF n) (xs : Fin n → M) :
    (fImp φ ψ).Realize Empty.elim xs ↔ (φ.Realize Empty.elim xs → ψ.Realize Empty.elim xs) := by
  simp [fImp]

@[simp]
private lemma realize_fIff {n : ℕ} (φ ψ : BF n) (xs : Fin n → M) :
    (fIff φ ψ).Realize Empty.elim xs ↔ (φ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim xs) := by
  simp [fIff]

@[simp]
private lemma realize_fMem {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (fMem i j).Realize Empty.elim xs ↔ Mem M (xs i) (xs j) := by
  change FirstOrder.Language.Structure.RelMap (L := LSet) SetRel.mem
      (fun k : Fin 2 => Term.realize (L := LSet) (Sum.elim Empty.elim xs)
        (![Term.var (L := LSet) (Sum.inr i),
          Term.var (L := LSet) (Sum.inr j)] k)) ↔
    FirstOrder.Language.Structure.RelMap (L := LSet) SetRel.mem ![xs i, xs j]
  have hvec : (fun k : Fin 2 => Term.realize (L := LSet) (Sum.elim Empty.elim xs)
      (![Term.var (L := LSet) (Sum.inr i),
        Term.var (L := LSet) (Sum.inr j)] k)) = ![xs i, xs j] := by
    funext k
    fin_cases k <;> rfl
  rw [hvec]

@[simp]
private lemma realize_fEq {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (fEq i j).Realize Empty.elim xs ↔ xs i = xs j := Iff.rfl

@[simp]
private lemma realize_fSub {n : ℕ} (i j : Fin n) (xs : Fin n → M) :
    (fSub i j).Realize Empty.elim xs ↔ IsSub M (xs i) (xs j) := by
  simp [fSub, IsSub]

@[simp]
private lemma realize_fSing {n : ℕ} (a s : Fin n) (xs : Fin n → M) :
    (fSing a s).Realize Empty.elim xs ↔ IsSing M (xs a) (xs s) := by
  simp [fSing, IsSing]

@[simp]
private lemma realize_fPair {n : ℕ} (a b p : Fin n) (xs : Fin n → M) :
    (fPair a b p).Realize Empty.elim xs ↔ IsPair M (xs a) (xs b) (xs p) := by
  simp [fPair, IsPair]

@[simp]
private lemma realize_fKPair {n : ℕ} (a b p : Fin n) (xs : Fin n → M) :
    (fKPair a b p).Realize Empty.elim xs ↔ IsKPair M (xs a) (xs b) (xs p) := by
  simp [fKPair, IsKPair, and_assoc]

private def RelApp (M : Type*) [LSet.Structure M] (R a b : M) : Prop :=
  ∃ p : M, Mem M p R ∧ IsKPair M a b p

@[simp]
private lemma realize_fRel {n : ℕ} (R a b : Fin n) (xs : Fin n → M) :
    (fRel R a b).Realize Empty.elim xs ↔ RelApp M (xs R) (xs a) (xs b) := by
  simp [fRel, RelApp]

private def InDom (M : Type*) [LSet.Structure M] (f x : M) : Prop :=
  ∃ y : M, RelApp M f x y

@[simp]
private lemma realize_fDom {n : ℕ} (f x : Fin n) (xs : Fin n → M) :
    (fDom f x).Realize Empty.elim xs ↔ InDom M (xs f) (xs x) := by
  simp [fDom, InDom]

@[simp]
private lemma realize_fIsTrans {n : ℕ} (i : Fin n) (xs : Fin n → M) :
    (fIsTrans i).Realize Empty.elim xs ↔ IsTransitive M (xs i) := by
  simp [fIsTrans, IsTransitive]

@[simp]
private lemma realize_fIsOrd {n : ℕ} (i : Fin n) (xs : Fin n → M) :
    (fIsOrd i).Realize Empty.elim xs ↔ IsOrdinal M (xs i) := by
  simp [fIsOrd, IsOrdinal, and_assoc, or_assoc]

private def IsFnOn (M : Type*) [LSet.Structure M] (f L' : M) : Prop :=
  (∀ p : M, Mem M p f → ∃ x y : M, Mem M x L' ∧ IsKPair M x y p) ∧
  (∀ x y₁ y₂ : M, RelApp M f x y₁ → RelApp M f x y₂ → y₁ = y₂)

@[simp]
private lemma realize_fIsFn {n : ℕ} (f L' : Fin n) (xs : Fin n → M) :
    (fIsFn f L').Realize Empty.elim xs ↔ IsFnOn M (xs f) (xs L') := by
  simp [fIsFn, IsFnOn]

private def IsApprox (M : Type*) [LSet.Structure M] (L' R f : M) : Prop :=
  IsFnOn M f L' ∧
  (∀ x c : M, InDom M f x → Mem M c L' → RelApp M R c x → InDom M f c) ∧
  (∀ x v : M, RelApp M f x v →
    ∀ z : M, Mem M z v ↔ ∃ c : M, Mem M c L' ∧ RelApp M R c x ∧ RelApp M f c z)

@[simp]
private lemma realize_fIsApprox {n : ℕ} (L' R f : Fin n) (xs : Fin n → M) :
    (fIsApprox L' R f).Realize Empty.elim xs ↔ IsApprox M (xs L') (xs R) (xs f) := by
  simp [fIsApprox, IsApprox, and_assoc]

end RealizeLemmas

-- =============================================================================
-- Section 2: Basic ZF utilities
-- =============================================================================

section BasicZF

variable {M : Type*} [LSet.Structure M]

private lemma zf_ext (h : ModelsZF M) {x y : M} (he : ∀ z, Mem M z x ↔ Mem M z y) : x = y :=
  h.1 x y he

private lemma zf_empty (h : ModelsZF M) : ∃ e : M, IsEmpty M e := h.2.1
private lemma zf_pair (h : ModelsZF M) (a b : M) : ∃ p : M, IsPair M a b p := h.2.2.1 a b
private lemma zf_union (h : ModelsZF M) (A : M) : ∃ U : M, IsUnion M A U := h.2.2.2.1 A
private lemma zf_powerset (h : ModelsZF M) (A : M) : ∃ P : M, IsPowerset M A P := h.2.2.2.2.1 A
private lemma zf_found (h : ModelsZF M) (A : M) (hne : ∃ x, Mem M x A) :
    ∃ x : M, Mem M x A ∧ ∀ y : M, Mem M y x → ¬ Mem M y A := h.2.2.2.2.2.2.1 A hne

private lemma zf_sep (h : ModelsZF M) {k : ℕ} (φ : BF (k + 1)) (p : Fin k → M) (A : M) :
    ∃ B : M, ∀ x : M, Mem M x B ↔ Mem M x A ∧ φ.Realize Empty.elim (Fin.cons x p) :=
  h.2.2.2.2.2.2.2.1 k φ p A

private lemma zf_repl (h : ModelsZF M) {k : ℕ} (φ : BF (k + 2)) (p : Fin k → M) (A : M)
    (hfun : ∀ x : M, Mem M x A → ∀ y₁ y₂ : M,
      φ.Realize Empty.elim (Fin.cons x (Fin.cons y₁ p)) →
      φ.Realize Empty.elim (Fin.cons x (Fin.cons y₂ p)) → y₁ = y₂) :
    ∃ B : M, ∀ y : M, Mem M y B ↔
      ∃ x : M, Mem M x A ∧ φ.Realize Empty.elim (Fin.cons x (Fin.cons y p)) :=
  h.2.2.2.2.2.2.2.2 k φ p A hfun

private lemma zf_sing (h : ModelsZF M) (a : M) : ∃ s : M, IsSing M a s := by
  obtain ⟨s, hs⟩ := zf_pair h a a
  exact ⟨s, fun z => by rw [hs, or_self]⟩

private lemma zf_kpair (h : ModelsZF M) (a b : M) : ∃ p : M, IsKPair M a b p := by
  obtain ⟨s, hs⟩ := zf_sing h a
  obtain ⟨q, hq⟩ := zf_pair h a b
  obtain ⟨p, hp⟩ := zf_pair h s q
  exact ⟨p, s, q, hs, hq, hp⟩

private lemma pair_symm {a b p : M} (h : IsPair M a b p) : IsPair M b a p :=
  fun z => (h z).trans or_comm

private lemma pair_unique (h : ModelsZF M) {a b p₁ p₂ : M}
    (h1 : IsPair M a b p₁) (h2 : IsPair M a b p₂) : p₁ = p₂ :=
  zf_ext h (fun z => (h1 z).trans (h2 z).symm)

private lemma sing_unique (h : ModelsZF M) {a s₁ s₂ : M}
    (h1 : IsSing M a s₁) (h2 : IsSing M a s₂) : s₁ = s₂ :=
  zf_ext h (fun z => (h1 z).trans (h2 z).symm)

private lemma kpair_unique (h : ModelsZF M) {a b p₁ p₂ : M}
    (h1 : IsKPair M a b p₁) (h2 : IsKPair M a b p₂) : p₁ = p₂ := by
  rcases h1 with ⟨s₁, q₁, hs₁, hq₁, hp₁⟩
  rcases h2 with ⟨s₂, q₂, hs₂, hq₂, hp₂⟩
  have hs : s₁ = s₂ := sing_unique h hs₁ hs₂
  have hq : q₁ = q₂ := pair_unique h hq₁ hq₂
  subst hs; subst hq
  exact pair_unique h hp₁ hp₂

private lemma pair_eq_iff {a b c d p : M}
    (h1 : IsPair M a b p) (h2 : IsPair M c d p) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := (h2 a).mp ((h1 a).mpr (Or.inl rfl))
  have hb : b = c ∨ b = d := (h2 b).mp ((h1 b).mpr (Or.inr rfl))
  have hc : c = a ∨ c = b := (h1 c).mp ((h2 c).mpr (Or.inl rfl))
  have hd : d = a ∨ d = b := (h1 d).mp ((h2 d).mpr (Or.inr rfl))
  rcases ha with h1' | h1'
  · rcases hb with h2' | h2'
    · rcases hd with h4' | h4'
      · exact Or.inl ⟨h1', h2'.trans (h1'.symm.trans h4'.symm)⟩
      · exact Or.inl ⟨h1', h4'.symm⟩
    · exact Or.inl ⟨h1', h2'⟩
  · rcases hb with h2' | h2'
    · exact Or.inr ⟨h1', h2'⟩
    · rcases hc with h3' | h3'
      · exact Or.inr ⟨h1', h2'.trans (h1'.symm.trans h3'.symm)⟩
      · exact Or.inr ⟨h1', h3'.symm⟩

private lemma kpair_inj {a b c d p : M}
    (h1 : IsKPair M a b p) (h2 : IsKPair M c d p) : a = c ∧ b = d := by
  rcases h1 with ⟨s₁, q₁, hs₁, hq₁, hp₁⟩
  rcases h2 with ⟨s₂, q₂, hs₂, hq₂, hp₂⟩
  have hsq := pair_eq_iff hp₁ hp₂
  rcases hsq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hac : a = c := (hs₂ a).mp ((hs₁ a).mpr rfl)
    subst hac
    have hbd := pair_eq_iff hq₁ hq₂
    rcases hbd with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h2.trans h1⟩
  · have hc : c = a := (hs₁ c).mp ((hq₂ c).mpr (Or.inl rfl))
    have hd : d = a := (hs₁ d).mp ((hq₂ d).mpr (Or.inr rfl))
    have hb : b = c := (hs₂ b).mp ((hq₁ b).mpr (Or.inr rfl))
    exact ⟨hc.symm, hb.trans (hc.trans hd.symm)⟩

private lemma kpair_mem_of_trans {T a b p : M} (hT : IsTransitive M T)
    (hp : Mem M p T) (hkp : IsKPair M a b p) : Mem M a T ∧ Mem M b T := by
  rcases hkp with ⟨_, q, _, hq, hpq⟩
  have hqT : Mem M q T := hT p q ((hpq q).mpr (Or.inr rfl)) hp
  exact ⟨hT q a ((hq a).mpr (Or.inl rfl)) hqT, hT q b ((hq b).mpr (Or.inr rfl)) hqT⟩

private lemma not_mem_self (h : ModelsZF M) (x : M) : ¬ Mem M x x := by
  intro hx
  obtain ⟨s, hs⟩ := zf_sing h x
  obtain ⟨y, hy, hmin⟩ := zf_found h s ⟨x, (hs x).mpr rfl⟩
  have hyx : y = x := (hs y).mp hy
  rw [hyx] at hmin
  exact hmin x hx ((hs x).mpr rfl)

private lemma zf_binUnion (h : ModelsZF M) (A B : M) :
    ∃ U : M, ∀ z : M, Mem M z U ↔ Mem M z A ∨ Mem M z B := by
  obtain ⟨p, hp⟩ := zf_pair h A B
  obtain ⟨U, hU⟩ := zf_union h p
  refine ⟨U, fun z => ?_⟩
  rw [hU]
  constructor
  · rintro ⟨x, hx, hzx⟩
    rcases (hp x).mp hx with rfl | rfl
    · exact Or.inl hzx
    · exact Or.inr hzx
  · rintro (hzA | hzB)
    · exact ⟨A, (hp A).mpr (Or.inl rfl), hzA⟩
    · exact ⟨B, (hp B).mpr (Or.inr rfl), hzB⟩

private lemma zf_succ (h : ModelsZF M) (x : M) : ∃ s : M, IsSucc M x s := by
  obtain ⟨sx, hsx⟩ := zf_sing h x
  obtain ⟨u, hu⟩ := zf_binUnion h x sx
  exact ⟨u, fun z => by rw [hu, hsx]⟩

private lemma zf_sdiff (h : ModelsZF M) (A B : M) :
    ∃ D : M, ∀ z : M, Mem M z D ↔ Mem M z A ∧ ¬ Mem M z B := by
  obtain ⟨D, hD⟩ := zf_sep h (fMem (0 : Fin 2) 1).not ![B] A
  refine ⟨D, fun z => ?_⟩
  simpa using hD z

private lemma zf_cartProd (h : ModelsZF M) (A B : M) :
    ∃ C : M, ∀ p : M, Mem M p C ↔ ∃ a b : M, Mem M a A ∧ Mem M b B ∧ IsKPair M a b p := by
  obtain ⟨U, hU⟩ := zf_binUnion h A B
  obtain ⟨P1, hP1⟩ := zf_powerset h U
  obtain ⟨P2, hP2⟩ := zf_powerset h P1
  let φ : BF 3 :=
    (fMem (Fin.last 3).castSucc (1 : Fin 3).castSucc.castSucc ⊓
      fMem (Fin.last 4) (2 : Fin 3).castSucc.castSucc ⊓
      fKPair (Fin.last 3).castSucc (Fin.last 4) (0 : Fin 3).castSucc.castSucc).ex.ex
  obtain ⟨C, hC⟩ := zf_sep h φ ![A, B] P2
  refine ⟨C, fun p => ?_⟩
  rw [hC]
  have hreal : φ.Realize Empty.elim (Fin.cons p ![A, B]) ↔
      ∃ a b : M, Mem M a A ∧ Mem M b B ∧ IsKPair M a b p := by
    simp [φ, and_assoc]
  rw [hreal]
  constructor
  · exact And.right
  · rintro ⟨a, b, ha, hb, hkp⟩
    refine ⟨?_, a, b, ha, hb, hkp⟩
    rw [hP2]
    intro w hw
    rcases hkp with ⟨s, q, hs, hq, hp⟩
    rw [hP1]
    rcases (hp w).mp hw with rfl | rfl
    · intro z hz
      rw [(hs z).mp hz]
      exact (hU a).mpr (Or.inl ha)
    · intro z hz
      rcases (hq z).mp hz with hza | hzb
      · rw [hza]; exact (hU a).mpr (Or.inl ha)
      · rw [hzb]; exact (hU b).mpr (Or.inr hb)

-- Cantor's theorem inside M (injective form): no K injects P = 𝒫(U) into U.
private lemma zf_cantor (h : ModelsZF M) {U P K : M} (hP : IsPowerset M U P)
    (htot : ∀ y : M, Mem M y P → ∃ x : M, Mem M x U ∧ RelApp M K y x)
    (hinj : ∀ y₁ y₂ x : M, Mem M y₁ P → Mem M y₂ P →
      RelApp M K y₁ x → RelApp M K y₂ x → y₁ = y₂) : False := by
  let φ : BF 3 :=
    (fImp (fMem (Fin.last 3) (1 : Fin 3).castSucc)
      (fImp (fRel (2 : Fin 3).castSucc (Fin.last 3) (0 : Fin 3).castSucc)
        (fMem (0 : Fin 3).castSucc (Fin.last 3)).not)).all
  obtain ⟨D, hD⟩ := zf_sep h φ ![P, K] U
  have hD_mem : ∀ x : M, Mem M x D ↔
      Mem M x U ∧ ∀ y : M, Mem M y P → RelApp M K y x → ¬ Mem M x y := by
    intro x
    simpa [φ] using hD x
  have hDP : Mem M D P := (hP D).mpr (fun x hx => ((hD_mem x).mp hx).1)
  obtain ⟨x, hxU, hK⟩ := htot D hDP
  by_cases hxD : Mem M x D
  · exact ((hD_mem x).mp hxD).2 D hDP hK hxD
  · apply hxD
    rw [hD_mem]
    refine ⟨hxU, fun y hyP hKy => ?_⟩
    have hyD : y = D := hinj y D x hyP hDP hKy hK
    subst hyD
    exact hxD

-- Cantor's theorem inside M (surjective form): no functional K on T ⊆ U surjects onto P = 𝒫(U).
private lemma zf_cantor_surj (h : ModelsZF M) {U P T K : M} (hP : IsPowerset M U P)
    (hTU : IsSub M T U)
    (hsurj : ∀ y : M, Mem M y P → ∃ x : M, Mem M x T ∧ RelApp M K x y)
    (hfun : ∀ x y₁ y₂ : M, Mem M x T → RelApp M K x y₁ → RelApp M K x y₂ → y₁ = y₂) : False := by
  let φ : BF 3 :=
    (fImp (fMem (Fin.last 3) (1 : Fin 3).castSucc)
      (fImp (fRel (2 : Fin 3).castSucc (0 : Fin 3).castSucc (Fin.last 3))
        (fMem (0 : Fin 3).castSucc (Fin.last 3)).not)).all
  obtain ⟨D, hD⟩ := zf_sep h φ ![P, K] T
  have hD_mem : ∀ x : M, Mem M x D ↔
      Mem M x T ∧ ∀ y : M, Mem M y P → RelApp M K x y → ¬ Mem M x y := by
    intro x
    simpa [φ] using hD x
  have hDP : Mem M D P := (hP D).mpr (fun x hx => hTU x ((hD_mem x).mp hx).1)
  obtain ⟨x, hxT, hK⟩ := hsurj D hDP
  by_cases hxD : Mem M x D
  · exact ((hD_mem x).mp hxD).2 D hDP hK hxD
  · apply hxD
    rw [hD_mem]
    refine ⟨hxT, fun y hyP hKy => ?_⟩
    have hyD : y = D := hfun x y D hxT hKy hK
    subst hyD
    exact hxD

private lemma ord_mem_isOrd {α β : M} (hα : IsOrdinal M α) (hβα : Mem M β α) :
    IsOrdinal M β :=
  ⟨hα.2.1 β hβα,
   fun y hy => hα.2.1 y (hα.1 β y hy hβα),
   fun y z hy hz => hα.2.2 y z (hα.1 β y hy hβα) (hα.1 β z hz hβα)⟩

private lemma ord_succ_isOrd {α s : M} (hα : IsOrdinal M α) (hs : IsSucc M α s) :
    IsOrdinal M s := by
  refine ⟨?_, ?_, ?_⟩
  · intro y z hzy hys
    rcases (hs y).mp hys with hyα | rfl
    · exact (hs z).mpr (Or.inl (hα.1 y z hzy hyα))
    · exact (hs z).mpr (Or.inl hzy)
  · intro y hys
    rcases (hs y).mp hys with hyα | rfl
    · exact hα.2.1 y hyα
    · exact hα.1
  · intro y z hys hzs
    rcases (hs y).mp hys with hyα | rfl <;> rcases (hs z).mp hzs with hzα | rfl
    · exact hα.2.2 y z hyα hzα
    · exact Or.inl hyα
    · exact Or.inr (Or.inr hzα)
    · exact Or.inr (Or.inl rfl)

private lemma ord_sub_mem_or_eq (h : ModelsZF M) {γ δ : M}
    (hγ : IsOrdinal M γ) (hδ : IsOrdinal M δ) (hsub : IsSub M γ δ) :
    Mem M γ δ ∨ γ = δ := by
  by_cases hgd : IsSub M δ γ
  · exact Or.inr (zf_ext h (fun z => ⟨fun hz => hsub z hz, fun hz => hgd z hz⟩))
  · left
    obtain ⟨D, hD⟩ := zf_sdiff h δ γ
    have hne : ∃ z, Mem M z D := by
      by_contra hnone
      apply hgd
      intro z hz
      by_contra hz'
      exact hnone ⟨z, (hD z).mpr ⟨hz, hz'⟩⟩
    obtain ⟨m, hmD, hmin⟩ := zf_found h D hne
    rcases (hD m).mp hmD with ⟨hmδ, hmγ⟩
    have hγm : γ = m := by
      apply zf_ext h
      intro z
      constructor
      · intro hzγ
        have hzδ : Mem M z δ := hsub z hzγ
        rcases hδ.2.2 z m hzδ hmδ with hzm | rfl | hmz
        · exact hzm
        · exact False.elim (hmγ hzγ)
        · exact False.elim (hmγ (hγ.1 z m hmz hzγ))
      · intro hzm
        have hzδ : Mem M z δ := hδ.1 m z hzm hmδ
        by_contra hzγ
        exact hmin z hzm ((hD z).mpr ⟨hzδ, hzγ⟩)
    exact hγm ▸ hmδ

private lemma ordinal_trichotomy (h : ModelsZF M) {α β : M}
    (hα : IsOrdinal M α) (hβ : IsOrdinal M β) :
    Mem M α β ∨ α = β ∨ Mem M β α := by
  by_cases h1 : IsSub M α β
  · rcases ord_sub_mem_or_eq h hα hβ h1 with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr (Or.inl rfl)
  · obtain ⟨D, hD⟩ := zf_sdiff h α β
    have hne : ∃ z, Mem M z D := by
      by_contra hnone
      apply h1
      intro z hz
      by_contra hz'
      exact hnone ⟨z, (hD z).mpr ⟨hz, hz'⟩⟩
    obtain ⟨m, hmD, hmin⟩ := zf_found h D hne
    rcases (hD m).mp hmD with ⟨hmα, hmβ⟩
    have hsub_βα : IsSub M β α := by
      intro z hzβ
      by_cases hzm : Mem M z m
      · exact hα.1 m z hzm hmα
      · have hmz : IsSub M m z := by
          intro w hwm
          have hwα : Mem M w α := hα.1 m w hwm hmα
          have hwβ : Mem M w β := by
            by_contra hwβ'
            exact hmin w hwm ((hD w).mpr ⟨hwα, hwβ'⟩)
          rcases hβ.2.2 w z hwβ hzβ with hwz | rfl | hzw
          · exact hwz
          · exact False.elim (hzm hwm)
          · exact False.elim (hzm (hα.2.1 m hmα w z hzw hwm))
        have hm_ord : IsOrdinal M m := ord_mem_isOrd hα hmα
        have hz_ord : IsOrdinal M z := ord_mem_isOrd hβ hzβ
        have hmβ' : Mem M m β := by
          rcases ord_sub_mem_or_eq h hm_ord hz_ord hmz with hlt | rfl
          · exact hβ.1 z m hlt hzβ
          · exact hzβ
        exact False.elim (hmβ hmβ')
    rcases ord_sub_mem_or_eq h hβ hα hsub_βα with hlt | rfl
    · exact Or.inr (Or.inr hlt)
    · exact Or.inr (Or.inl rfl)

private lemma limit_succ_mem (h : ModelsZF M) {α β : M}
    (hlim : IsLimitOrdinal M α) (hβα : Mem M β α) :
    ∃ s : M, IsSucc M β s ∧ Mem M s α := by
  obtain ⟨γ, hγα, hβγ⟩ := hlim.2.2 β hβα
  obtain ⟨s, hs⟩ := zf_succ h β
  refine ⟨s, hs, ?_⟩
  have hs_ord : IsOrdinal M s := ord_succ_isOrd (ord_mem_isOrd hlim.1 hβα) hs
  have hγ_ord : IsOrdinal M γ := ord_mem_isOrd hlim.1 hγα
  have hsγ : IsSub M s γ := by
    intro z hzs
    rcases (hs z).mp hzs with hzβ | rfl
    · exact hγ_ord.1 β z hzβ hβγ
    · exact hβγ
  rcases ord_sub_mem_or_eq h hs_ord hγ_ord hsγ with hlt | rfl
  · exact hlim.1.1 γ s hlt hγα
  · exact hγα

end BasicZF

-- =============================================================================
-- Section 3: Cumulative Hierarchy (`IsCumulFn`) Lemmas
-- =============================================================================

section CumulHierarchy

variable {M : Type*} [LSet.Structure M]

private lemma cumul_val_unique {α F γ v₁ v₂ : M} (hF : IsCumulFn M α F)
    (hγ : Mem M γ α ∨ γ = α) (h1 : RelApp M F γ v₁) (h2 : RelApp M F γ v₂) : v₁ = v₂ := by
  obtain ⟨v, _, hvuniq⟩ := hF.2.1 γ hγ
  exact (hvuniq v₁ h1).trans (hvuniq v₂ h2).symm

private lemma cumul_mem_iff {α F γ v : M} (hF : IsCumulFn M α F)
    (hrel : RelApp M F γ v) (z : M) :
    Mem M z v ↔ ∃ δ w : M, Mem M δ γ ∧ RelApp M F δ w ∧ IsSub M z w := by
  rcases hrel with ⟨p, hpF, hkp⟩
  rw [hF.2.2 γ v p hpF hkp z]
  constructor
  · rintro ⟨δ, w, q, hδγ, hqF, hkq, hsub⟩
    exact ⟨δ, w, hδγ, ⟨q, hqF, hkq⟩, hsub⟩
  · rintro ⟨δ, w, hδγ, ⟨q, hqF, hkq⟩, hsub⟩
    exact ⟨δ, w, q, hδγ, hqF, hkq, hsub⟩

private lemma cumul_mono {α F γ₁ γ₂ v₁ v₂ : M} (hα : IsOrdinal M α) (hF : IsCumulFn M α F)
    (hγ₂ : Mem M γ₂ α ∨ γ₂ = α) (h1 : RelApp M F γ₁ v₁) (h2 : RelApp M F γ₂ v₂)
    (h12 : Mem M γ₁ γ₂) : IsSub M v₁ v₂ := by
  intro z hz1
  obtain ⟨δ, w, hδ1, hFw, hzw⟩ := (cumul_mem_iff hF h1 z).mp hz1
  have htr : IsTransitive M γ₂ := by
    rcases hγ₂ with h | rfl
    · exact hα.2.1 γ₂ h
    · exact hα.1
  exact (cumul_mem_iff hF h2 z).mpr ⟨δ, w, htr γ₁ δ hδ1 h12, hFw, hzw⟩

private lemma cumul_trans {α F γ v : M} (hα : IsOrdinal M α) (hF : IsCumulFn M α F)
    (hγ : Mem M γ α ∨ γ = α) (hrel : RelApp M F γ v) : IsTransitive M v := by
  intro y z hzy hyv
  obtain ⟨δ, w, hδγ, hFw, hyw⟩ := (cumul_mem_iff hF hrel y).mp hyv
  have hzw : Mem M z w := hyw z hzy
  exact cumul_mono hα hF hγ hFw hrel hδγ z hzw

private lemma cumul_sub_closed {α F γ v z w : M} (hF : IsCumulFn M α F)
    (hrel : RelApp M F γ v) (hz : Mem M z v) (hwz : IsSub M w z) : Mem M w v := by
  obtain ⟨δ, u, hδγ, hFu, hzu⟩ := (cumul_mem_iff hF hrel z).mp hz
  exact (cumul_mem_iff hF hrel w).mpr ⟨δ, u, hδγ, hFu, fun t ht => hzu t (hwz t ht)⟩

private lemma cumul_succ_powerset {α α1 F1 Vα Vα1 : M}
    (hα1 : IsOrdinal M α1) (hs : IsSucc M α α1) (hF1 : IsCumulFn M α1 F1)
    (hVα : RelApp M F1 α Vα) (hVα1 : RelApp M F1 α1 Vα1) :
    IsPowerset M Vα Vα1 := by
  intro z
  rw [cumul_mem_iff hF1 hVα1 z]
  constructor
  · rintro ⟨δ, w, hδα1, hFw, hzw⟩
    rcases (hs δ).mp hδα1 with hδα | hδα
    · have hwV : IsSub M w Vα :=
        cumul_mono hα1 hF1 (Or.inl ((hs α).mpr (Or.inr rfl))) hFw hVα hδα
      exact fun t ht => hwV t (hzw t ht)
    · rw [hδα] at hFw
      have hw : w = Vα :=
        cumul_val_unique hF1 (Or.inl ((hs α).mpr (Or.inr rfl))) hFw hVα
      exact hw ▸ hzw
  · intro hzV
    exact ⟨α, Vα, (hs α).mpr (Or.inr rfl), hVα, hzV⟩

private lemma cumul_unique (h : ModelsZF M) {α β F₁ F₂ : M}
    (hα : IsOrdinal M α) (hβ : IsOrdinal M β)
    (hF₁ : IsCumulFn M α F₁) (hF₂ : IsCumulFn M β F₂) :
    ∀ γ v₁ v₂ : M, (Mem M γ α ∨ γ = α) → (Mem M γ β ∨ γ = β) →
      RelApp M F₁ γ v₁ → RelApp M F₂ γ v₂ → v₁ = v₂ := by
  obtain ⟨α1, hα1⟩ := zf_succ h α
  let φ : BF 3 :=
    (fRel (1 : Fin 3).castSucc.castSucc (0 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc ⊓
      fRel (2 : Fin 3).castSucc.castSucc (0 : Fin 3).castSucc.castSucc (Fin.last 4) ⊓
      (fEq (Fin.last 3).castSucc (Fin.last 4)).not).ex.ex
  obtain ⟨S, hS⟩ := zf_sep h φ ![F₁, F₂] α1
  have hS_mem : ∀ γ : M, Mem M γ S ↔
      (Mem M γ α ∨ γ = α) ∧ ∃ v₁ v₂ : M, RelApp M F₁ γ v₁ ∧ RelApp M F₂ γ v₂ ∧ v₁ ≠ v₂ := by
    intro γ
    rw [hS, hα1]
    simp [φ, and_assoc]
  intro γ v₁ v₂ hγα hγβ h1 h2
  by_contra hne
  obtain ⟨m, hmS, hmin⟩ := zf_found h S ⟨γ, (hS_mem γ).mpr ⟨hγα, v₁, v₂, h1, h2, hne⟩⟩
  rcases (hS_mem m).mp hmS with ⟨hmα, u₁, u₂, hu1, hu2, hune⟩
  have hmβ : Mem M m β ∨ m = β := by
    rcases hu2 with ⟨p, hpF₂, hkp⟩
    obtain ⟨γ', v', hγ'β, hkp'⟩ := hF₂.1 p hpF₂
    exact (kpair_inj hkp hkp').1 ▸ hγ'β
  have hδ_le_α : ∀ δ, Mem M δ m → Mem M δ α := by
    intro δ hδm
    rcases hmα with hm | rfl
    · exact hα.1 m δ hδm hm
    · exact hδm
  have hδ_le_β : ∀ δ, Mem M δ m → Mem M δ β := by
    intro δ hδm
    rcases hmβ with hm | rfl
    · exact hβ.1 m δ hδm hm
    · exact hδm
  apply hune
  apply zf_ext h
  intro z
  rw [cumul_mem_iff hF₁ hu1 z, cumul_mem_iff hF₂ hu2 z]
  constructor
  · rintro ⟨δ, w, hδm, hFw1, hzw⟩
    obtain ⟨w₂, hFw2, _⟩ := hF₂.2.1 δ (Or.inl (hδ_le_β δ hδm))
    have hww : w = w₂ := by
      by_contra hwne
      exact hmin δ hδm ((hS_mem δ).mpr ⟨Or.inl (hδ_le_α δ hδm), w, w₂, hFw1, hFw2, hwne⟩)
    exact ⟨δ, w₂, hδm, hFw2, hww ▸ hzw⟩
  · rintro ⟨δ, w, hδm, hFw2, hzw⟩
    obtain ⟨w₁, hFw1, _⟩ := hF₁.2.1 δ (Or.inl (hδ_le_α δ hδm))
    have hww : w₁ = w := by
      by_contra hwne
      exact hmin δ hδm ((hS_mem δ).mpr ⟨Or.inl (hδ_le_α δ hδm), w₁, w, hFw1, hFw2, hwne⟩)
    exact ⟨δ, w₁, hδm, hFw1, hww.symm ▸ hzw⟩

private lemma cumul_ord_sub (h : ModelsZF M) {α F : M}
    (hα : IsOrdinal M α) (hF : IsCumulFn M α F) :
    ∀ γ v : M, (Mem M γ α ∨ γ = α) → RelApp M F γ v → IsSub M γ v := by
  obtain ⟨α1, hα1⟩ := zf_succ h α
  let φ : BF 2 :=
    (fRel (1 : Fin 2).castSucc (0 : Fin 2).castSucc (Fin.last 2) ⊓
      (fSub (0 : Fin 2).castSucc (Fin.last 2)).not).ex
  obtain ⟨S, hS⟩ := zf_sep h φ ![F] α1
  have hS_mem : ∀ γ : M, Mem M γ S ↔
      (Mem M γ α ∨ γ = α) ∧ ∃ v : M, RelApp M F γ v ∧ ¬ IsSub M γ v := by
    intro γ
    rw [hS, hα1]
    simp [φ]
  intro γ v hγα hFv
  by_contra hnsub
  obtain ⟨m, hmS, hmin⟩ := zf_found h S ⟨γ, (hS_mem γ).mpr ⟨hγα, v, hFv, hnsub⟩⟩
  rcases (hS_mem m).mp hmS with ⟨hmα, u, hFu, hmu⟩
  apply hmu
  intro δ hδm
  have hδα : Mem M δ α := by
    rcases hmα with hm | rfl
    · exact hα.1 m δ hδm hm
    · exact hδm
  obtain ⟨w, hFw, _⟩ := hF.2.1 δ (Or.inl hδα)
  have hδw : IsSub M δ w := by
    by_contra hdw
    exact hmin δ hδm ((hS_mem δ).mpr ⟨Or.inl hδα, w, hFw, hdw⟩)
  exact (cumul_mem_iff hF hFu δ).mpr ⟨δ, w, hδm, hFw, hδw⟩

private lemma cumul_ord_mem_lt (h : ModelsZF M) {α F : M}
    (hα : IsOrdinal M α) (hF : IsCumulFn M α F) :
    ∀ γ v ξ : M, (Mem M γ α ∨ γ = α) → RelApp M F γ v →
      IsOrdinal M ξ → Mem M ξ v → Mem M ξ γ := by
  obtain ⟨α1, hα1⟩ := zf_succ h α
  let φ : BF 2 :=
    (fRel (1 : Fin 2).castSucc.castSucc (0 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc ⊓
      fMem (Fin.last 3) (Fin.last 2).castSucc ⊓
      fIsOrd (Fin.last 3) ⊓
      (fMem (Fin.last 3) (0 : Fin 2).castSucc.castSucc).not).ex.ex
  obtain ⟨S, hS⟩ := zf_sep h φ ![F] α1
  have hS_mem : ∀ γ : M, Mem M γ S ↔
      (Mem M γ α ∨ γ = α) ∧ ∃ v ξ : M, RelApp M F γ v ∧ Mem M ξ v ∧
        IsOrdinal M ξ ∧ ¬ Mem M ξ γ := by
    intro γ
    rw [hS, hα1]
    simp [φ, and_assoc]
  intro γ v ξ hγα hFv hξ hξv
  by_contra hξn
  obtain ⟨m, hmS, hmin⟩ := zf_found h S ⟨γ, (hS_mem γ).mpr ⟨hγα, v, ξ, hFv, hξv, hξ, hξn⟩⟩
  rcases (hS_mem m).mp hmS with ⟨hmα, u, ζ, hFu, hζu, hζ, hζm⟩
  obtain ⟨η, w, hηm, hFw, hζw⟩ := (cumul_mem_iff hF hFu ζ).mp hζu
  have hm_ord : IsOrdinal M m := by
    rcases hmα with hm | rfl
    · exact ord_mem_isOrd hα hm
    · exact hα
  have hη_ord : IsOrdinal M η := ord_mem_isOrd hm_ord hηm
  have hηζ : Mem M η ζ := by
    rcases ordinal_trichotomy h hζ hm_ord with hlt | rfl | hgt
    · exact False.elim (hζm hlt)
    · exact hηm
    · exact hζ.1 m η hηm hgt
  have hηw : Mem M η w := hζw η hηζ
  have hηα : Mem M η α := by
    rcases hmα with hm | rfl
    · exact hα.1 m η hηm hm
    · exact hηm
  exact hmin η hηm ((hS_mem η).mpr ⟨Or.inl hηα, w, η, hFw, hηw, hη_ord, not_mem_self h η⟩)

private lemma cumul_limit_empty_mem {α F Vα e : M}
    (hlim : IsLimitOrdinal M α) (hF : IsCumulFn M α F)
    (hVα : RelApp M F α Vα) (he : IsEmpty M e) : Mem M e Vα := by
  obtain ⟨δ, hδα⟩ := hlim.2.1
  obtain ⟨w, hFw, _⟩ := hF.2.1 δ (Or.inl hδα)
  exact (cumul_mem_iff hF hVα e).mpr ⟨δ, w, hδα, hFw, fun z hz => False.elim (he z hz)⟩

private lemma cumul_limit_pair_mem (h : ModelsZF M) {α F Vα a b p : M}
    (hlim : IsLimitOrdinal M α) (hF : IsCumulFn M α F)
    (hVα : RelApp M F α Vα) (ha : Mem M a Vα) (hb : Mem M b Vα)
    (hp : IsPair M a b p) : Mem M p Vα := by
  obtain ⟨δ₁, w₁, hδ₁, hFw₁, haw₁⟩ := (cumul_mem_iff hF hVα a).mp ha
  obtain ⟨δ₂, w₂, hδ₂, hFw₂, hbw₂⟩ := (cumul_mem_iff hF hVα b).mp hb
  obtain ⟨s₁, hs₁, hs₁α⟩ := limit_succ_mem h hlim hδ₁
  obtain ⟨s₂, hs₂, hs₂α⟩ := limit_succ_mem h hlim hδ₂
  obtain ⟨u₁, hFu₁, _⟩ := hF.2.1 s₁ (Or.inl hs₁α)
  obtain ⟨u₂, hFu₂, _⟩ := hF.2.1 s₂ (Or.inl hs₂α)
  have hau₁ : Mem M a u₁ :=
    (cumul_mem_iff hF hFu₁ a).mpr ⟨δ₁, w₁, (hs₁ δ₁).mpr (Or.inr rfl), hFw₁, haw₁⟩
  have hbu₂ : Mem M b u₂ :=
    (cumul_mem_iff hF hFu₂ b).mpr ⟨δ₂, w₂, (hs₂ δ₂).mpr (Or.inr rfl), hFw₂, hbw₂⟩
  rcases hlim.1.2.2 s₁ s₂ hs₁α hs₂α with hlt | rfl | hgt
  · have hau₂ : Mem M a u₂ := cumul_mono hlim.1 hF (Or.inl hs₂α) hFu₁ hFu₂ hlt a hau₁
    refine (cumul_mem_iff hF hVα p).mpr ⟨s₂, u₂, hs₂α, hFu₂, fun z hz => ?_⟩
    rcases (hp z).mp hz with rfl | rfl
    · exact hau₂
    · exact hbu₂
  · refine (cumul_mem_iff hF hVα p).mpr ⟨s₁, u₁, hs₁α, hFu₁, fun z hz => ?_⟩
    rcases (hp z).mp hz with rfl | rfl
    · exact hau₁
    · exact (cumul_val_unique hF (Or.inl hs₁α) hFu₂ hFu₁) ▸ hbu₂
  · have hbu₁ : Mem M b u₁ := cumul_mono hlim.1 hF (Or.inl hs₁α) hFu₂ hFu₁ hgt b hbu₂
    refine (cumul_mem_iff hF hVα p).mpr ⟨s₁, u₁, hs₁α, hFu₁, fun z hz => ?_⟩
    rcases (hp z).mp hz with rfl | rfl
    · exact hau₁
    · exact hbu₁

private lemma cumul_limit_sing_mem (h : ModelsZF M) {α F Vα a s : M}
    (hlim : IsLimitOrdinal M α) (hF : IsCumulFn M α F)
    (hVα : RelApp M F α Vα) (ha : Mem M a Vα) (hs : IsSing M a s) : Mem M s Vα :=
  cumul_limit_pair_mem h hlim hF hVα ha ha (fun z => by rw [hs, or_self])

private lemma cumul_limit_kpair_mem (h : ModelsZF M) {α F Vα a b p : M}
    (hlim : IsLimitOrdinal M α) (hF : IsCumulFn M α F)
    (hVα : RelApp M F α Vα) (ha : Mem M a Vα) (hb : Mem M b Vα)
    (hp : IsKPair M a b p) : Mem M p Vα := by
  rcases hp with ⟨s, q, hs, hq, hsq⟩
  exact cumul_limit_pair_mem h hlim hF hVα
    (cumul_limit_sing_mem h hlim hF hVα ha hs)
    (cumul_limit_pair_mem h hlim hF hVα ha hb hq) hsq

private lemma cumul_restrict_mem (h : ModelsZF M) {α F Vα δ : M}
    (hlim : IsLimitOrdinal M α) (hF : IsCumulFn M α F)
    (hVα : RelApp M F α Vα) (hδα : Mem M δ α) :
    ∃ Fδ : M, IsCumulFn M δ Fδ ∧ Mem M Fδ Vα ∧
      ∀ p : M, Mem M p Fδ ↔
        Mem M p F ∧ ∃ γ v : M, (Mem M γ δ ∨ γ = δ) ∧ IsKPair M γ v p := by
  let φ : BF 2 :=
    ((fMem (Fin.last 2).castSucc (1 : Fin 2).castSucc.castSucc ⊔
        fEq (Fin.last 2).castSucc (1 : Fin 2).castSucc.castSucc) ⊓
      fKPair (Fin.last 2).castSucc (Fin.last 3) (0 : Fin 2).castSucc.castSucc).ex.ex
  obtain ⟨Fδ, hFδ⟩ := zf_sep h φ ![δ] F
  have hFδ_mem : ∀ p : M, Mem M p Fδ ↔
      Mem M p F ∧ ∃ γ v : M, (Mem M γ δ ∨ γ = δ) ∧ IsKPair M γ v p := by
    intro p
    rw [hFδ]
    simp [φ]
  have hγ_in_α : ∀ {γ : M}, (Mem M γ δ ∨ γ = δ) → Mem M γ α := by
    intro γ hγ
    rcases hγ with hlt | rfl
    · exact hlim.1.1 δ γ hlt hδα
    · exact hδα
  have hIs : IsCumulFn M δ Fδ := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact ((hFδ_mem p).mp hp).2
    · intro γ hγδ
      obtain ⟨v, ⟨p, hpF, hkp⟩, hvuniq⟩ := hF.2.1 γ (Or.inl (hγ_in_α hγδ))
      refine ⟨v, ⟨p, (hFδ_mem p).mpr ⟨hpF, γ, v, hγδ, hkp⟩, hkp⟩, ?_⟩
      rintro v' ⟨p', hp'Fδ, hkp'⟩
      exact hvuniq v' ⟨p', ((hFδ_mem p').mp hp'Fδ).1, hkp'⟩
    · intro γ v p hpFδ hkp z
      rcases (hFδ_mem p).mp hpFδ with ⟨hpF, γ', v', hγ'δ, hkp'⟩
      have hγγ' : γ = γ' := (kpair_inj hkp hkp').1
      subst hγγ'
      rw [hF.2.2 γ v p hpF hkp z]
      constructor
      · rintro ⟨η, w, q, hηγ, hqF, hkq, hzw⟩
        have hηδ : Mem M η δ := by
          rcases hγ'δ with hlt | rfl
          · exact hlim.1.2.1 δ hδα γ η hηγ hlt
          · exact hηγ
        exact ⟨η, w, q, hηγ, (hFδ_mem q).mpr ⟨hqF, η, w, Or.inl hηδ, hkq⟩, hkq, hzw⟩
      · rintro ⟨η, w, q, hηγ, hqFδ, hkq, hzw⟩
        exact ⟨η, w, q, hηγ, ((hFδ_mem q).mp hqFδ).1, hkq, hzw⟩
  obtain ⟨s1, hs1, hs1α⟩ := limit_succ_mem h hlim hδα
  obtain ⟨s2, hs2, hs2α⟩ := limit_succ_mem h hlim hs1α
  obtain ⟨s3, hs3, hs3α⟩ := limit_succ_mem h hlim hs2α
  obtain ⟨w0, hFw0, _⟩ := hF.2.1 δ (Or.inl hδα)
  obtain ⟨w1, hFw1, _⟩ := hF.2.1 s1 (Or.inl hs1α)
  obtain ⟨w2, hFw2, _⟩ := hF.2.1 s2 (Or.inl hs2α)
  obtain ⟨w3, hFw3, _⟩ := hF.2.1 s3 (Or.inl hs3α)
  have hFδ_sub : IsSub M Fδ w3 := by
    intro p hpFδ
    rcases (hFδ_mem p).mp hpFδ with ⟨hpF, γ, v, hγδ, hkp⟩
    have hγw1 : Mem M γ w1 := by
      have hγw0 : IsSub M γ w0 := by
        rcases hγδ with hlt | heq
        · have hγ_sub_v :=
            cumul_ord_sub h hlim.1 hF γ v (Or.inl (hγ_in_α (Or.inl hlt))) ⟨p, hpF, hkp⟩
          have hv_sub_w0 := cumul_mono hlim.1 hF (Or.inl hδα) ⟨p, hpF, hkp⟩ hFw0 hlt
          exact fun t ht => hv_sub_w0 t (hγ_sub_v t ht)
        · rw [heq]
          exact cumul_ord_sub h hlim.1 hF δ w0 (Or.inl hδα) hFw0
      exact (cumul_mem_iff hF hFw1 γ).mpr ⟨δ, w0, (hs1 δ).mpr (Or.inr rfl), hFw0, hγw0⟩
    have hvw1 : Mem M v w1 := by
      have hv_sub_w0 : IsSub M v w0 := by
        rcases hγδ with hlt | heq
        · exact cumul_mono hlim.1 hF (Or.inl hδα) ⟨p, hpF, hkp⟩ hFw0 hlt
        · rw [heq] at hkp
          have hveq : v = w0 := cumul_val_unique hF (Or.inl hδα) ⟨p, hpF, hkp⟩ hFw0
          exact hveq ▸ fun t ht => ht
      exact (cumul_mem_iff hF hFw1 v).mpr ⟨δ, w0, (hs1 δ).mpr (Or.inr rfl), hFw0, hv_sub_w0⟩
    rcases hkp with ⟨sg, qg, hsg, hqg, hpg⟩
    have hsgw2 : Mem M sg w2 := by
      refine (cumul_mem_iff hF hFw2 sg).mpr
        ⟨s1, w1, (hs2 s1).mpr (Or.inr rfl), hFw1, fun z hz => ?_⟩
      rw [(hsg z).mp hz]; exact hγw1
    have hqgw2 : Mem M qg w2 := by
      refine (cumul_mem_iff hF hFw2 qg).mpr
        ⟨s1, w1, (hs2 s1).mpr (Or.inr rfl), hFw1, fun z hz => ?_⟩
      rcases (hqg z).mp hz with rfl | rfl
      · exact hγw1
      · exact hvw1
    refine (cumul_mem_iff hF hFw3 p).mpr
      ⟨s2, w2, (hs3 s2).mpr (Or.inr rfl), hFw2, fun z hz => ?_⟩
    rcases (hpg z).mp hz with rfl | rfl
    · exact hsgw2
    · exact hqgw2
  have hFδVα : Mem M Fδ Vα :=
    (cumul_mem_iff hF hVα Fδ).mpr ⟨s3, w3, hs3α, hFw3, hFδ_sub⟩
  exact ⟨Fδ, hIs, hFδVα, hFδ_mem⟩

end CumulHierarchy

-- =============================================================================
-- Section 4: Axioms (2) & (3), internalizing `(V_α, ∈)` and `j` on `L'`
-- =============================================================================

section MainDisproof

variable {M : Type*} [LSet.Structure M]

private structure ModelData (M : Type*) [LSet.Structure M] where
  zf : ModelsZF M
  α : M
  α1 : M
  Vα : M
  Vα1 : M
  j : M → M
  hlim : IsLimitOrdinal M α
  hsucc : IsSucc M α α1
  hVα_stage : IsCumulStage M α Vα
  hVα1_stage : IsCumulStage M α1 Vα1
  hj_maps : ∀ x : M, Mem M x Vα → Mem M (j x) Vα1
  hj_inj : ∀ x y : M, Mem M x Vα → Mem M y Vα → j x = j y → x = y
  hj_surj : ∀ y : M, Mem M y Vα1 → ∃ x : M, Mem M x Vα ∧ j x = y
  hax2 : ∀ A : M, ∃ B : M, ∀ z : M, Mem M z B ↔
    ∃ m n p : M, Mem M m Vα ∧ Mem M n Vα ∧ IsPair M n m p ∧ Mem M p A ∧
      IsPair M (j m) (j n) z
  hax3 : ∀ A : M, ∃ B : M, ∀ z : M, Mem M z B ↔
    ∃ m n q : M, Mem M m Vα ∧ Mem M n Vα ∧ IsPair M (j m) (j n) q ∧ Mem M q A ∧
      IsPair M n m z

private lemma ax2_image (d : ModelData M) {X : M} (hX : IsSub M X d.Vα) :
    ∃ X' : M, ∀ y : M, Mem M y X' ↔ ∃ x : M, Mem M x X ∧ y = d.j x := by
  obtain ⟨PX, hPX⟩ := zf_powerset d.zf X
  let φ : BF 2 :=
    (fMem (Fin.last 2) (1 : Fin 2).castSucc ⊓
      fSing (Fin.last 2) (0 : Fin 2).castSucc).ex
  obtain ⟨S, hS⟩ := zf_sep d.zf φ ![X] PX
  have hS_mem : ∀ s : M, Mem M s S ↔ ∃ x : M, Mem M x X ∧ IsSing M x s := by
    intro s
    rw [hS]
    have hr : φ.Realize Empty.elim (Fin.cons s ![X]) ↔ ∃ x : M, Mem M x X ∧ IsSing M x s := by
      simp [φ]
    rw [hr]
    constructor
    · exact And.right
    · rintro ⟨x, hxX, hxs⟩
      refine ⟨(hPX s).mpr (fun z hz => by rw [(hxs z).mp hz]; exact hxX), x, hxX, hxs⟩
  obtain ⟨B, hB⟩ := d.hax2 S
  obtain ⟨U, hU⟩ := zf_union d.zf B
  refine ⟨U, fun y => ?_⟩
  rw [hU]
  constructor
  · rintro ⟨z, hzB, hyz⟩
    obtain ⟨m, n, p, _, _, hnm, hpS, hjmjn⟩ := (hB z).mp hzB
    obtain ⟨x, hxX, hxs⟩ := (hS_mem p).mp hpS
    have hn : n = x := (hxs n).mp ((hnm n).mpr (Or.inl rfl))
    have hm : m = x := (hxs m).mp ((hnm m).mpr (Or.inr rfl))
    rw [hm, hn] at hjmjn
    rcases (hjmjn y).mp hyz with rfl | rfl
    · exact ⟨x, hxX, rfl⟩
    · exact ⟨x, hxX, rfl⟩
  · rintro ⟨x, hxX, rfl⟩
    obtain ⟨s, hs⟩ := zf_sing d.zf x
    obtain ⟨z, hz⟩ := zf_sing d.zf (d.j x)
    have hsS : Mem M s S := (hS_mem s).mpr ⟨x, hxX, hs⟩
    have hzB : Mem M z B :=
      (hB z).mpr ⟨x, x, s, hX x hxX, hX x hxX,
        fun t => by rw [hs, or_self], hsS, fun t => by rw [hz, or_self]⟩
    exact ⟨z, hzB, (hz (d.j x)).mpr rfl⟩

private lemma ax3_preimage (d : ModelData M) {Y : M} :
    ∃ X : M, ∀ x : M, Mem M x X ↔ Mem M x d.Vα ∧ Mem M (d.j x) Y := by
  obtain ⟨PY, hPY⟩ := zf_powerset d.zf Y
  let φ : BF 2 :=
    (fMem (Fin.last 2) (1 : Fin 2).castSucc ⊓
      fSing (Fin.last 2) (0 : Fin 2).castSucc).ex
  obtain ⟨S, hS⟩ := zf_sep d.zf φ ![Y] PY
  have hS_mem : ∀ s : M, Mem M s S ↔ ∃ y : M, Mem M y Y ∧ IsSing M y s := by
    intro s
    rw [hS]
    have hr : φ.Realize Empty.elim (Fin.cons s ![Y]) ↔ ∃ y : M, Mem M y Y ∧ IsSing M y s := by
      simp [φ]
    rw [hr]
    constructor
    · exact And.right
    · rintro ⟨y, hyY, hys⟩
      refine ⟨(hPY s).mpr (fun z hz => by rw [(hys z).mp hz]; exact hyY), y, hyY, hys⟩
  obtain ⟨B, hB⟩ := d.hax3 S
  obtain ⟨U, hU⟩ := zf_union d.zf B
  refine ⟨U, fun x => ?_⟩
  rw [hU]
  constructor
  · rintro ⟨z, hzB, hxz⟩
    obtain ⟨m, n, q, hmV, hnV, hjmjn, hqS, hnm⟩ := (hB z).mp hzB
    obtain ⟨y, hyY, hys⟩ := (hS_mem q).mp hqS
    have hjm : d.j m = y := (hys (d.j m)).mp ((hjmjn (d.j m)).mpr (Or.inl rfl))
    have hjn : d.j n = y := (hys (d.j n)).mp ((hjmjn (d.j n)).mpr (Or.inr rfl))
    rcases (hnm x).mp hxz with rfl | rfl
    · exact ⟨hnV, hjn.symm ▸ hyY⟩
    · exact ⟨hmV, hjm.symm ▸ hyY⟩
  · rintro ⟨hxV, hjxY⟩
    obtain ⟨q, hq⟩ := zf_sing d.zf (d.j x)
    obtain ⟨z, hz⟩ := zf_sing d.zf x
    have hqS : Mem M q S := (hS_mem q).mpr ⟨d.j x, hjxY, hq⟩
    have hzB : Mem M z B :=
      (hB z).mpr ⟨x, x, q, hxV, hxV,
        fun t => by rw [hq, or_self], hqS, fun t => by rw [hz, or_self]⟩
    exact ⟨z, hzB, (hz x).mpr rfl⟩

private lemma pair_mem_ax2_iff (d : ModelData M) {A B a b q : M}
    (hB : ∀ z : M, Mem M z B ↔
      ∃ m n p : M, Mem M m d.Vα ∧ Mem M n d.Vα ∧ IsPair M n m p ∧ Mem M p A ∧
        IsPair M (d.j m) (d.j n) z)
    (ha : Mem M a d.Vα) (hb : Mem M b d.Vα) (hq : IsPair M (d.j a) (d.j b) q) :
    Mem M q B ↔ ∃ p : M, IsPair M a b p ∧ Mem M p A := by
  rw [hB]
  constructor
  · rintro ⟨m, n, p, hmV, hnV, hnm, hpA, hjmjn⟩
    rcases pair_eq_iff hjmjn hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hma : m = a := d.hj_inj m a hmV ha h1
      have hnb : n = b := d.hj_inj n b hnV hb h2
      rw [hma, hnb] at hnm
      exact ⟨p, pair_symm hnm, hpA⟩
    · have hmb : m = b := d.hj_inj m b hmV hb h1
      have hna : n = a := d.hj_inj n a hnV ha h2
      rw [hmb, hna] at hnm
      exact ⟨p, hnm, hpA⟩
  · rintro ⟨p, hab, hpA⟩
    exact ⟨b, a, p, hb, ha, hab, hpA, pair_symm hq⟩

-- Mostowski collapse + Cantor contradiction from a `ModelData M`.
private lemma modelData_false (d : ModelData M) : False := by
  -- Extract cumulative hierarchy functions F for Vα and F1 for Vα1
  obtain ⟨F, pF, hF, hpF, hkpF⟩ := d.hVα_stage
  have hVα : RelApp M F d.α d.Vα := ⟨pF, hpF, hkpF⟩
  obtain ⟨F1, pF1, hF1, hpF1, hkpF1⟩ := d.hVα1_stage
  have hVα1 : RelApp M F1 d.α1 d.Vα1 := ⟨pF1, hpF1, hkpF1⟩
  have hα1_ord : IsOrdinal M d.α1 := ord_succ_isOrd d.hlim.1 d.hsucc
  have hVα_trans : IsTransitive M d.Vα := cumul_trans d.hlim.1 hF (Or.inr rfl) hVα
  have hVα_pow : IsPowerset M d.Vα d.Vα1 := by
    obtain ⟨Vα', hF1_Vα', _⟩ := hF1.2.1 d.α (Or.inl ((d.hsucc d.α).mpr (Or.inr rfl)))
    have hEq : d.Vα = Vα' :=
      cumul_unique d.zf d.hlim.1 hα1_ord hF hF1 d.α d.Vα Vα'
        (Or.inr rfl) (Or.inl ((d.hsucc d.α).mpr (Or.inr rfl))) hVα hF1_Vα'
    exact cumul_succ_powerset hα1_ord d.hsucc hF1 (hEq ▸ hF1_Vα') hVα1
  -- Distinct tags 0 = ∅ and 1 = {∅} inside Vα
  obtain ⟨e0, he0⟩ := zf_empty d.zf
  obtain ⟨e1, he1⟩ := zf_sing d.zf e0
  have he0_ne_e1 : e0 ≠ e1 := fun h => he0 e0 (h ▸ (he1 e0).mpr rfl)
  have he0_Vα : Mem M e0 d.Vα := cumul_limit_empty_mem d.hlim hF hVα he0
  have he1_Vα : Mem M e1 d.Vα := cumul_limit_sing_mem d.zf d.hlim hF hVα he0_Vα he1
  -- Construct L = {(0, x) | x ∈ Vα}, R = {(1, x) | x ∈ Vα}, P1 = Vα \ L
  let φTag : BF 3 :=
    (fMem (Fin.last 3) (2 : Fin 3).castSucc ⊓
      fKPair (1 : Fin 3).castSucc (Fin.last 3) (0 : Fin 3).castSucc).ex
  obtain ⟨L, hL_raw⟩ := zf_sep d.zf φTag ![e0, d.Vα] d.Vα
  have hL : ∀ p : M, Mem M p L ↔ ∃ x : M, Mem M x d.Vα ∧ IsKPair M e0 x p := by
    intro p
    rw [hL_raw]
    have hr : φTag.Realize Empty.elim (Fin.cons p ![e0, d.Vα]) ↔
        ∃ x : M, Mem M x d.Vα ∧ IsKPair M e0 x p := by simp [φTag]
    rw [hr]
    exact ⟨And.right, fun ⟨x, hx, hkp⟩ =>
      ⟨cumul_limit_kpair_mem d.zf d.hlim hF hVα he0_Vα hx hkp, x, hx, hkp⟩⟩
  have hL_sub : IsSub M L d.Vα := fun p hp => ((hL_raw p).mp hp).1
  obtain ⟨R, hR_raw⟩ := zf_sep d.zf φTag ![e1, d.Vα] d.Vα
  have hR : ∀ p : M, Mem M p R ↔ ∃ x : M, Mem M x d.Vα ∧ IsKPair M e1 x p := by
    intro p
    rw [hR_raw]
    have hr : φTag.Realize Empty.elim (Fin.cons p ![e1, d.Vα]) ↔
        ∃ x : M, Mem M x d.Vα ∧ IsKPair M e1 x p := by simp [φTag]
    rw [hr]
    exact ⟨And.right, fun ⟨x, hx, hkp⟩ =>
      ⟨cumul_limit_kpair_mem d.zf d.hlim hF hVα he1_Vα hx hkp, x, hx, hkp⟩⟩
  have hR_sub : IsSub M R d.Vα := fun p hp => ((hR_raw p).mp hp).1
  have hLR_disj : ∀ p : M, Mem M p L → ¬ Mem M p R := by
    intro p hpL hpR
    obtain ⟨_, _, hkp1⟩ := (hL p).mp hpL
    obtain ⟨_, _, hkp2⟩ := (hR p).mp hpR
    exact he0_ne_e1 (kpair_inj hkp1 hkp2).1
  obtain ⟨P1, hP1⟩ := zf_sdiff d.zf d.Vα L
  have hP1_sub : IsSub M P1 d.Vα := fun x hx => ((hP1 x).mp hx).1
  -- Images L' = j[L], R' = j[R], P1' = j[P1]
  obtain ⟨L', hL'⟩ := ax2_image d hL_sub
  obtain ⟨R', hR'⟩ := ax2_image d hR_sub
  obtain ⟨P1', hP1'⟩ := ax2_image d hP1_sub
  have hL'_sub : IsSub M L' d.Vα1 := by
    intro y hy
    obtain ⟨p, hpL, rfl⟩ := (hL' y).mp hy
    exact d.hj_maps p (hL_sub p hpL)
  -- Construct unordered-pair sets A_eq, A_mem, A_1, A_0 inside Vα
  let φEq : BF 4 :=
    (fMem (Fin.last 4).castSucc.castSucc (3 : Fin 4).castSucc.castSucc.castSucc ⊓
      fKPair (1 : Fin 4).castSucc.castSucc.castSucc (Fin.last 4).castSucc.castSucc
        (Fin.last 5).castSucc ⊓
      fKPair (2 : Fin 4).castSucc.castSucc.castSucc (Fin.last 4).castSucc.castSucc (Fin.last 6) ⊓
      fPair (Fin.last 5).castSucc (Fin.last 6) (0 : Fin 4).castSucc.castSucc.castSucc).ex.ex.ex
  obtain ⟨A_eq, hA_eq_raw⟩ := zf_sep d.zf φEq ![e0, e1, d.Vα] d.Vα
  have hA_eq : ∀ p : M, Mem M p A_eq ↔
      ∃ x l r : M, Mem M x d.Vα ∧ IsKPair M e0 x l ∧ IsKPair M e1 x r ∧ IsPair M l r p := by
    intro p
    rw [hA_eq_raw]
    have hr : φEq.Realize Empty.elim (Fin.cons p ![e0, e1, d.Vα]) ↔
        ∃ x l r : M, Mem M x d.Vα ∧ IsKPair M e0 x l ∧ IsKPair M e1 x r ∧ IsPair M l r p := by
      simp [φEq, and_assoc]
    rw [hr]
    exact ⟨And.right, fun ⟨x, l, r, hx, hl, hr', hp⟩ =>
      ⟨cumul_limit_pair_mem d.zf d.hlim hF hVα
        (cumul_limit_kpair_mem d.zf d.hlim hF hVα he0_Vα hx hl)
        (cumul_limit_kpair_mem d.zf d.hlim hF hVα he1_Vα hx hr') hp,
        x, l, r, hx, hl, hr', hp⟩⟩
  let φMem : BF 4 :=
    (fMem (Fin.last 4).castSucc.castSucc.castSucc
        (3 : Fin 4).castSucc.castSucc.castSucc.castSucc ⊓
      fMem (Fin.last 5).castSucc.castSucc (3 : Fin 4).castSucc.castSucc.castSucc.castSucc ⊓
      fMem (Fin.last 4).castSucc.castSucc.castSucc (Fin.last 5).castSucc.castSucc ⊓
      fKPair (1 : Fin 4).castSucc.castSucc.castSucc.castSucc
        (Fin.last 4).castSucc.castSucc.castSucc (Fin.last 6).castSucc ⊓
      fKPair (2 : Fin 4).castSucc.castSucc.castSucc.castSucc
        (Fin.last 5).castSucc.castSucc (Fin.last 7) ⊓
      fPair (Fin.last 6).castSucc (Fin.last 7)
        (0 : Fin 4).castSucc.castSucc.castSucc.castSucc).ex.ex.ex.ex
  obtain ⟨A_mem, hA_mem_raw⟩ := zf_sep d.zf φMem ![e0, e1, d.Vα] d.Vα
  have hA_mem : ∀ p : M, Mem M p A_mem ↔
      ∃ x y l r : M, Mem M x d.Vα ∧ Mem M y d.Vα ∧ Mem M x y ∧
        IsKPair M e0 x l ∧ IsKPair M e1 y r ∧ IsPair M l r p := by
    intro p
    rw [hA_mem_raw]
    have hr : φMem.Realize Empty.elim (Fin.cons p ![e0, e1, d.Vα]) ↔
        ∃ x y l r : M, Mem M x d.Vα ∧ Mem M y d.Vα ∧ Mem M x y ∧
          IsKPair M e0 x l ∧ IsKPair M e1 y r ∧ IsPair M l r p := by
      simp [φMem, and_assoc]
    rw [hr]
    exact ⟨And.right, fun ⟨x, y, l, r, hx, hy, hxy, hl, hr', hp⟩ =>
      ⟨cumul_limit_pair_mem d.zf d.hlim hF hVα
        (cumul_limit_kpair_mem d.zf d.hlim hF hVα he0_Vα hx hl)
        (cumul_limit_kpair_mem d.zf d.hlim hF hVα he1_Vα hy hr') hp,
        x, y, l, r, hx, hy, hxy, hl, hr', hp⟩⟩
  let φPairTag : BF 3 :=
    (fMem (Fin.last 3).castSucc (2 : Fin 3).castSucc.castSucc ⊓
      fKPair (1 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc (Fin.last 4) ⊓
      fPair (Fin.last 3).castSucc (Fin.last 4) (0 : Fin 3).castSucc.castSucc).ex.ex
  obtain ⟨A_1, hA_1_raw⟩ := zf_sep d.zf φPairTag ![e0, P1] d.Vα
  have hA_1 : ∀ p : M, Mem M p A_1 ↔
      ∃ x l : M, Mem M x P1 ∧ IsKPair M e0 x l ∧ IsPair M x l p := by
    intro p
    rw [hA_1_raw]
    have hr : φPairTag.Realize Empty.elim (Fin.cons p ![e0, P1]) ↔
        ∃ x l : M, Mem M x P1 ∧ IsKPair M e0 x l ∧ IsPair M x l p := by
      simp [φPairTag, and_assoc]
    rw [hr]
    exact ⟨And.right, fun ⟨x, l, hx, hl, hp⟩ =>
      ⟨cumul_limit_pair_mem d.zf d.hlim hF hVα (hP1_sub x hx)
        (cumul_limit_kpair_mem d.zf d.hlim hF hVα he0_Vα (hP1_sub x hx) hl) hp,
        x, l, hx, hl, hp⟩⟩
  obtain ⟨A_0, hA_0_raw⟩ := zf_sep d.zf φPairTag ![e1, L] d.Vα
  have hA_0 : ∀ p : M, Mem M p A_0 ↔
      ∃ x r : M, Mem M x L ∧ IsKPair M e1 x r ∧ IsPair M x r p := by
    intro p
    rw [hA_0_raw]
    have hr : φPairTag.Realize Empty.elim (Fin.cons p ![e1, L]) ↔
        ∃ x r : M, Mem M x L ∧ IsKPair M e1 x r ∧ IsPair M x r p := by
      simp [φPairTag, and_assoc]
    rw [hr]
    exact ⟨And.right, fun ⟨x, r, hx, hr', hp⟩ =>
      ⟨cumul_limit_pair_mem d.zf d.hlim hF hVα (hL_sub x hx)
        (cumul_limit_kpair_mem d.zf d.hlim hF hVα he1_Vα (hL_sub x hx) hr') hp,
        x, r, hx, hr', hp⟩⟩
  -- Apply Axiom 2 to obtain E_eq', E_mem', E_1', E_0'
  obtain ⟨E_eq', hE_eq'⟩ := d.hax2 A_eq
  obtain ⟨E_mem', hE_mem'⟩ := d.hax2 A_mem
  obtain ⟨E_1', hE_1'⟩ := d.hax2 A_1
  obtain ⟨E_0', hE_0'⟩ := d.hax2 A_0
  -- Characterize E_eq' on (j(0, y), j(1, z))
  have hEq_edge : ∀ {y z ly rz q : M}, Mem M y d.Vα → Mem M z d.Vα →
      IsKPair M e0 y ly → IsKPair M e1 z rz → IsPair M (d.j ly) (d.j rz) q →
      (Mem M q E_eq' ↔ y = z) := by
    intro y z ly rz q hy hz hly hrz hq
    have hlyL : Mem M ly L := (hL ly).mpr ⟨y, hy, hly⟩
    have hrzR : Mem M rz R := (hR rz).mpr ⟨z, hz, hrz⟩
    rw [pair_mem_ax2_iff d hE_eq' (hL_sub ly hlyL) (hR_sub rz hrzR) hq]
    constructor
    · rintro ⟨p, hp, hpA⟩
      obtain ⟨w, lw, rw', hw, hlw, hrw, hpw⟩ := (hA_eq p).mp hpA
      have hlwL : Mem M lw L := (hL lw).mpr ⟨w, hw, hlw⟩
      have hrwR : Mem M rw' R := (hR rw').mpr ⟨w, hw, hrw⟩
      rcases pair_eq_iff hp hpw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hly; rw [h2] at hrz
        exact (kpair_inj hly hlw).2.trans (kpair_inj hrz hrw).2.symm
      · exact False.elim (hLR_disj ly hlyL (h1 ▸ hrwR))
    · rintro rfl
      obtain ⟨p, hp⟩ := zf_pair d.zf ly rz
      exact ⟨p, hp, (hA_eq p).mpr ⟨y, ly, rz, hy, hly, hrz, hp⟩⟩
  -- Characterize E_mem' on (j(0, x), j(1, y))
  have hMem_edge : ∀ {x y lx ry q : M}, Mem M x d.Vα → Mem M y d.Vα →
      IsKPair M e0 x lx → IsKPair M e1 y ry → IsPair M (d.j lx) (d.j ry) q →
      (Mem M q E_mem' ↔ Mem M x y) := by
    intro x y lx ry q hx hy hlx hry hq
    have hlxL : Mem M lx L := (hL lx).mpr ⟨x, hx, hlx⟩
    have hryR : Mem M ry R := (hR ry).mpr ⟨y, hy, hry⟩
    rw [pair_mem_ax2_iff d hE_mem' (hL_sub lx hlxL) (hR_sub ry hryR) hq]
    constructor
    · rintro ⟨p, hp, hpA⟩
      obtain ⟨x', y', lx', ry', hx', hy', hx'y', hlx', hry', hpw⟩ := (hA_mem p).mp hpA
      have hry'R : Mem M ry' R := (hR ry').mpr ⟨y', hy', hry'⟩
      rcases pair_eq_iff hp hpw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hlx; rw [h2] at hry
        rw [(kpair_inj hlx hlx').2, (kpair_inj hry hry').2]
        exact hx'y'
      · exact False.elim (hLR_disj lx hlxL (h1 ▸ hry'R))
    · intro hxy
      obtain ⟨p, hp⟩ := zf_pair d.zf lx ry
      exact ⟨p, hp, (hA_mem p).mpr ⟨x, y, lx, ry, hx, hy, hxy, hlx, hry, hp⟩⟩
  -- Construct R_ord ⊆ L' × L'
  obtain ⟨C_LL, hC_LL⟩ := zf_cartProd d.zf L' L'
  let φRord : BF 4 :=
    (fKPair (Fin.last 4).castSucc.castSucc.castSucc.castSucc
        (Fin.last 5).castSucc.castSucc.castSucc
        (0 : Fin 4).castSucc.castSucc.castSucc.castSucc.castSucc ⊓
      fMem (Fin.last 6).castSucc.castSucc (1 : Fin 4).castSucc.castSucc.castSucc.castSucc.castSucc ⊓
      fPair (Fin.last 5).castSucc.castSucc.castSucc (Fin.last 6).castSucc.castSucc
        (Fin.last 7).castSucc ⊓
      fMem (Fin.last 7).castSucc (2 : Fin 4).castSucc.castSucc.castSucc.castSucc.castSucc ⊓
      fPair (Fin.last 4).castSucc.castSucc.castSucc.castSucc (Fin.last 6).castSucc.castSucc
        (Fin.last 8) ⊓
      fMem (Fin.last 8) (3 : Fin 4).castSucc.castSucc.castSucc.castSucc.castSucc).ex.ex.ex.ex.ex
  obtain ⟨R_ord, hR_ord_raw⟩ := zf_sep d.zf φRord ![R', E_eq', E_mem'] C_LL
  have hR_ord_rel : ∀ a a' : M, RelApp M R_ord a a' ↔
      Mem M a L' ∧ Mem M a' L' ∧ ∃ b' q1 q2 : M, Mem M b' R' ∧
        IsPair M a' b' q1 ∧ Mem M q1 E_eq' ∧ IsPair M a b' q2 ∧ Mem M q2 E_mem' := by
    intro a a'
    constructor
    · rintro ⟨p, hpR, hkp⟩
      rcases (hR_ord_raw p).mp hpR with ⟨hpC, hφ⟩
      obtain ⟨a₁, a₁', ha₁, ha₁', hkp₁⟩ := (hC_LL p).mp hpC
      obtain ⟨rfl, rfl⟩ := kpair_inj hkp hkp₁
      have hr : ∃ a₂ a₂' b' q1 q2 : M, IsKPair M a₂ a₂' p ∧ Mem M b' R' ∧
          IsPair M a₂' b' q1 ∧ Mem M q1 E_eq' ∧ IsPair M a₂ b' q2 ∧ Mem M q2 E_mem' := by
        simpa [φRord, and_assoc] using hφ
      rcases hr with ⟨a₂, a₂', b', q1, q2, hkp₂, hb', hq1, hq1E, hq2, hq2E⟩
      obtain ⟨rfl, rfl⟩ := kpair_inj hkp hkp₂
      exact ⟨ha₁, ha₁', b', q1, q2, hb', hq1, hq1E, hq2, hq2E⟩
    · rintro ⟨ha, ha', b', q1, q2, hb', hq1, hq1E, hq2, hq2E⟩
      obtain ⟨p, hkp⟩ := zf_kpair d.zf a a'
      refine ⟨p, (hR_ord_raw p).mpr ⟨(hC_LL p).mpr ⟨a, a', ha, ha', hkp⟩, ?_⟩, hkp⟩
      simp [φRord, and_assoc]
      exact ⟨a, a', hkp, b', hb', q1, hq1, hq1E, q2, hq2, hq2E⟩
  have hR_ord_iff : ∀ {x y lx ly : M}, Mem M x d.Vα → Mem M y d.Vα →
      IsKPair M e0 x lx → IsKPair M e0 y ly →
      (RelApp M R_ord (d.j lx) (d.j ly) ↔ Mem M x y) := by
    intro x y lx ly hx hy hlx hly
    rw [hR_ord_rel]
    have hlxL' : Mem M (d.j lx) L' := (hL' _).mpr ⟨lx, (hL lx).mpr ⟨x, hx, hlx⟩, rfl⟩
    have hlyL' : Mem M (d.j ly) L' := (hL' _).mpr ⟨ly, (hL ly).mpr ⟨y, hy, hly⟩, rfl⟩
    constructor
    · rintro ⟨_, _, b', q1, q2, hb'R', hq1, hq1E, hq2, hq2E⟩
      obtain ⟨rz, hrzR, rfl⟩ := (hR' b').mp hb'R'
      obtain ⟨z, hz, hrz⟩ := (hR rz).mp hrzR
      have hyz : y = z := (hEq_edge hy hz hly hrz hq1).mp hq1E
      rw [← hyz] at hrz
      exact (hMem_edge hx hy hlx hrz hq2).mp hq2E
    · intro hxy
      obtain ⟨ry, hry⟩ := zf_kpair d.zf e1 y
      have hryR' : Mem M (d.j ry) R' := (hR' _).mpr ⟨ry, (hR ry).mpr ⟨y, hy, hry⟩, rfl⟩
      obtain ⟨q1, hq1⟩ := zf_pair d.zf (d.j ly) (d.j ry)
      obtain ⟨q2, hq2⟩ := zf_pair d.zf (d.j lx) (d.j ry)
      exact ⟨hlxL', hlyL', d.j ry, q1, q2, hryR', hq1,
        (hEq_edge hy hy hly hry hq1).mpr rfl, hq2, (hMem_edge hx hy hlx hry hq2).mpr hxy⟩
  -- Construct G_bij ⊆ L' × Vα1
  obtain ⟨C_LV, hC_LV⟩ := zf_cartProd d.zf L' d.Vα1
  let φG : BF 7 :=
    (fKPair (Fin.last 7).castSucc (Fin.last 8) (0 : Fin 7).castSucc.castSucc ⊓
      ((fMem (Fin.last 8) (1 : Fin 7).castSucc.castSucc ⊓
        (fPair (Fin.last 8).castSucc (Fin.last 7).castSucc.castSucc (Fin.last 9) ⊓
          fMem (Fin.last 9) (2 : Fin 7).castSucc.castSucc.castSucc).ex) ⊔
       (fMem (Fin.last 8) (3 : Fin 7).castSucc.castSucc ⊓
        (fMem (Fin.last 9).castSucc.castSucc
            (4 : Fin 7).castSucc.castSucc.castSucc.castSucc.castSucc ⊓
          fPair (Fin.last 7).castSucc.castSucc.castSucc.castSucc
            (Fin.last 9).castSucc.castSucc (Fin.last 10).castSucc ⊓
          fMem (Fin.last 10).castSucc (5 : Fin 7).castSucc.castSucc.castSucc.castSucc.castSucc ⊓
          fPair (Fin.last 8).castSucc.castSucc.castSucc (Fin.last 9).castSucc.castSucc
            (Fin.last 11) ⊓
          fMem (Fin.last 11)
            (6 : Fin 7).castSucc.castSucc.castSucc.castSucc.castSucc).ex.ex.ex))).ex.ex
  obtain ⟨G_bij, hG_raw⟩ := zf_sep d.zf φG ![P1', E_1', L', R', E_eq', E_0'] C_LV
  have hG_rel : ∀ a u : M, RelApp M G_bij a u ↔
      Mem M a L' ∧ Mem M u d.Vα1 ∧
        ((Mem M u P1' ∧ ∃ q : M, IsPair M u a q ∧ Mem M q E_1') ∨
         (Mem M u L' ∧ ∃ b' q1 q2 : M, Mem M b' R' ∧
           IsPair M a b' q1 ∧ Mem M q1 E_eq' ∧ IsPair M u b' q2 ∧ Mem M q2 E_0')) := by
    intro a u
    constructor
    · rintro ⟨p, hpG, hkp⟩
      rcases (hG_raw p).mp hpG with ⟨hpC, hφ⟩
      obtain ⟨a₁, u₁, ha₁, hu₁, hkp₁⟩ := (hC_LV p).mp hpC
      obtain ⟨rfl, rfl⟩ := kpair_inj hkp hkp₁
      have hr : ∃ a₂ u₂ : M, IsKPair M a₂ u₂ p ∧
          ((Mem M u₂ P1' ∧ ∃ q : M, IsPair M u₂ a₂ q ∧ Mem M q E_1') ∨
           (Mem M u₂ L' ∧ ∃ b' q1 q2 : M, Mem M b' R' ∧
             IsPair M a₂ b' q1 ∧ Mem M q1 E_eq' ∧ IsPair M u₂ b' q2 ∧ Mem M q2 E_0')) := by
        simpa [φG, and_assoc] using hφ
      rcases hr with ⟨a₂, u₂, hkp₂, hbr⟩
      obtain ⟨rfl, rfl⟩ := kpair_inj hkp hkp₂
      exact ⟨ha₁, hu₁, hbr⟩
    · rintro ⟨ha, hu, hbr⟩
      obtain ⟨p, hkp⟩ := zf_kpair d.zf a u
      refine ⟨p, (hG_raw p).mpr ⟨(hC_LV p).mpr ⟨a, u, ha, hu, hkp⟩, ?_⟩, hkp⟩
      simp [φG, and_assoc]
      refine ⟨a, u, hkp, ?_⟩
      rcases hbr with h1 | ⟨huL', b', q1, q2, hb', hq1, hq1E, hq2, hq2E⟩
      · exact Or.inl h1
      · exact Or.inr ⟨huL', b', hb', q1, hq1, hq1E, q2, hq2, hq2E⟩
  have hG_iff : ∀ {x lx u : M}, Mem M x d.Vα → IsKPair M e0 x lx →
      (RelApp M G_bij (d.j lx) u ↔ u = d.j x) := by
    intro x lx u hx hlx
    have hlxL : Mem M lx L := (hL lx).mpr ⟨x, hx, hlx⟩
    have hlxL' : Mem M (d.j lx) L' := (hL' _).mpr ⟨lx, hlxL, rfl⟩
    rw [hG_rel]
    constructor
    · rintro ⟨_, _, ⟨huP1', q, hq, hqE⟩ | ⟨huL', b', q1, q2, hb'R', hq1, hq1E, hq2, hq2E⟩⟩
      · obtain ⟨v, hvP1, rfl⟩ := (hP1' u).mp huP1'
        obtain ⟨p, hp, hpA⟩ :=
          (pair_mem_ax2_iff d hE_1' (hP1_sub v hvP1) (hL_sub lx hlxL) hq).mp hqE
        obtain ⟨w, lw, hwP1, hlw, hpw⟩ := (hA_1 p).mp hpA
        have hlwL : Mem M lw L := (hL lw).mpr ⟨w, hP1_sub w hwP1, hlw⟩
        rcases pair_eq_iff hp hpw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2] at hlx
          rw [h1, (kpair_inj hlx hlw).2]
        · exact False.elim (((hP1 v).mp hvP1).2 (h1 ▸ hlwL))
      · obtain ⟨rz, hrzR, rfl⟩ := (hR' b').mp hb'R'
        obtain ⟨z, hz, hrz⟩ := (hR rz).mp hrzR
        have hxz : x = z := (hEq_edge hx hz hlx hrz hq1).mp hq1E
        rw [← hxz] at hrz
        have hrzR' : Mem M rz R := (hR rz).mpr ⟨x, hx, hrz⟩
        obtain ⟨v, hvL, rfl⟩ := (hL' u).mp huL'
        obtain ⟨p, hp, hpA⟩ :=
          (pair_mem_ax2_iff d hE_0' (hL_sub v hvL) (hR_sub rz hrzR') hq2).mp hq2E
        obtain ⟨w, rw', hwL, hrw, hpw⟩ := (hA_0 p).mp hpA
        have hrwR : Mem M rw' R := (hR rw').mpr ⟨w, hL_sub w hwL, hrw⟩
        rcases pair_eq_iff hp hpw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2] at hrz
          rw [h1, (kpair_inj hrz hrw).2]
        · exact False.elim (hLR_disj v hvL (h1 ▸ hrwR))
    · rintro rfl
      refine ⟨hlxL', d.hj_maps x hx, ?_⟩
      by_cases hxL : Mem M x L
      · right
        have hxjL' : Mem M (d.j x) L' := (hL' _).mpr ⟨x, hxL, rfl⟩
        obtain ⟨rx, hrx⟩ := zf_kpair d.zf e1 x
        have hrxR : Mem M rx R := (hR rx).mpr ⟨x, hx, hrx⟩
        have hrxR' : Mem M (d.j rx) R' := (hR' _).mpr ⟨rx, hrxR, rfl⟩
        obtain ⟨q1, hq1⟩ := zf_pair d.zf (d.j lx) (d.j rx)
        obtain ⟨q2, hq2⟩ := zf_pair d.zf (d.j x) (d.j rx)
        obtain ⟨p2, hp2⟩ := zf_pair d.zf x rx
        refine ⟨hxjL', d.j rx, q1, q2, hrxR', hq1,
          (hEq_edge hx hx hlx hrx hq1).mpr rfl, hq2, ?_⟩
        exact (pair_mem_ax2_iff d hE_0' hx (hR_sub rx hrxR) hq2).mpr
          ⟨p2, hp2, (hA_0 p2).mpr ⟨x, rx, hxL, hrx, hp2⟩⟩
      · left
        have hxP1 : Mem M x P1 := (hP1 x).mpr ⟨hx, hxL⟩
        have hxjP1' : Mem M (d.j x) P1' := (hP1' _).mpr ⟨x, hxP1, rfl⟩
        obtain ⟨q, hq⟩ := zf_pair d.zf (d.j x) (d.j lx)
        obtain ⟨p, hp⟩ := zf_pair d.zf x lx
        refine ⟨hxjP1', q, hq, ?_⟩
        exact (pair_mem_ax2_iff d hE_1' hx (hL_sub lx hlxL) hq).mpr
          ⟨p, hp, (hA_1 p).mpr ⟨x, lx, hxP1, hlx, hp⟩⟩
  -- ===========================================================================
  -- Section 5: Mostowski collapse of `(L', R_ord)` inside `M`
  -- ===========================================================================
  have hR_ord_wf : ∀ X : M, IsSub M X L' → (∃ a : M, Mem M a X) →
      ∃ a : M, Mem M a X ∧ ∀ c : M, Mem M c L' → RelApp M R_ord c a → ¬ Mem M c X := by
    intro X hXL' ⟨a0, ha0X⟩
    obtain ⟨X0, hX0⟩ := ax3_preimage d (Y := X)
    let φPre : BF 3 :=
      (fKPair (1 : Fin 3).castSucc (0 : Fin 3).castSucc (Fin.last 3) ⊓
        fMem (Fin.last 3) (2 : Fin 3).castSucc).ex
    obtain ⟨Y, hY⟩ := zf_sep d.zf φPre ![e0, X0] d.Vα
    have hY_mem : ∀ x : M, Mem M x Y ↔
        Mem M x d.Vα ∧ ∃ lx : M, IsKPair M e0 x lx ∧ Mem M (d.j lx) X := by
      intro x
      rw [hY]
      have hr : φPre.Realize Empty.elim (Fin.cons x ![e0, X0]) ↔
          ∃ lx : M, IsKPair M e0 x lx ∧ Mem M lx X0 := by simp [φPre]
      rw [hr]
      constructor
      · rintro ⟨hx, lx, hlx, hlxX0⟩
        exact ⟨hx, lx, hlx, ((hX0 lx).mp hlxX0).2⟩
      · rintro ⟨hx, lx, hlx, hjlxX⟩
        exact ⟨hx, lx, hlx, (hX0 lx).mpr
          ⟨cumul_limit_kpair_mem d.zf d.hlim hF hVα he0_Vα hx hlx, hjlxX⟩⟩
    obtain ⟨l0, hl0L, rfl⟩ := (hL' a0).mp (hXL' a0 ha0X)
    obtain ⟨x0, hx0, hl0⟩ := (hL l0).mp hl0L
    obtain ⟨xm, hxmY, hxm_min⟩ := zf_found d.zf Y ⟨x0, (hY_mem x0).mpr ⟨hx0, l0, hl0, ha0X⟩⟩
    obtain ⟨hxmV, lxm, hlxm, hjlxmX⟩ := (hY_mem xm).mp hxmY
    refine ⟨d.j lxm, hjlxmX, fun c hcL' hca hcX => ?_⟩
    obtain ⟨lc, hlcL, rfl⟩ := (hL' c).mp hcL'
    obtain ⟨xc, hxcV, hlc⟩ := (hL lc).mp hlcL
    have hxcxm : Mem M xc xm := (hR_ord_iff hxcV hxmV hlc hlxm).mp hca
    exact hxm_min xc hxcxm ((hY_mem xc).mpr ⟨hxcV, lc, hlc, hcX⟩)
  have hR_ord_ext : ∀ a b : M, Mem M a L' → Mem M b L' →
      (∀ c : M, Mem M c L' → (RelApp M R_ord c a ↔ RelApp M R_ord c b)) → a = b := by
    intro a b haL' hbL' hext
    obtain ⟨la, hlaL, rfl⟩ := (hL' a).mp haL'
    obtain ⟨xa, hxaV, hla⟩ := (hL la).mp hlaL
    obtain ⟨lb, hlbL, rfl⟩ := (hL' b).mp hbL'
    obtain ⟨xb, hxbV, hlb⟩ := (hL lb).mp hlbL
    have hxab : xa = xb := by
      apply zf_ext d.zf
      intro z
      constructor
      · intro hza
        have hzV : Mem M z d.Vα := hVα_trans xa z hza hxaV
        obtain ⟨lz, hlz⟩ := zf_kpair d.zf e0 z
        have hlzL' : Mem M (d.j lz) L' := (hL' _).mpr ⟨lz, (hL lz).mpr ⟨z, hzV, hlz⟩, rfl⟩
        exact (hR_ord_iff hzV hxbV hlz hlb).mp
          ((hext (d.j lz) hlzL').mp ((hR_ord_iff hzV hxaV hlz hla).mpr hza))
      · intro hzb
        have hzV : Mem M z d.Vα := hVα_trans xb z hzb hxbV
        obtain ⟨lz, hlz⟩ := zf_kpair d.zf e0 z
        have hlzL' : Mem M (d.j lz) L' := (hL' _).mpr ⟨lz, (hL lz).mpr ⟨z, hzV, hlz⟩, rfl⟩
        exact (hR_ord_iff hzV hxaV hlz hla).mp
          ((hext (d.j lz) hlzL').mpr ((hR_ord_iff hzV hxbV hlz hlb).mpr hzb))
    rw [hxab] at hla
    rw [kpair_unique d.zf hla hlb]
  -- Coherence of approximations
  have hcohere : ∀ f₁ f₂ : M, IsApprox M L' R_ord f₁ → IsApprox M L' R_ord f₂ →
      ∀ a v₁ v₂ : M, RelApp M f₁ a v₁ → RelApp M f₂ a v₂ → v₁ = v₂ := by
    intro f₁ f₂ hf₁ hf₂ a v₁ v₂ hv₁ hv₂
    let φDiff : BF 3 :=
      (fRel (1 : Fin 3).castSucc.castSucc (0 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc ⊓
        fRel (2 : Fin 3).castSucc.castSucc (0 : Fin 3).castSucc.castSucc (Fin.last 4) ⊓
        (fEq (Fin.last 3).castSucc (Fin.last 4)).not).ex.ex
    obtain ⟨D, hD⟩ := zf_sep d.zf φDiff ![f₁, f₂] L'
    have hD_mem : ∀ x : M, Mem M x D ↔
        Mem M x L' ∧ ∃ u₁ u₂ : M, RelApp M f₁ x u₁ ∧ RelApp M f₂ x u₂ ∧ u₁ ≠ u₂ := by
      intro x
      rw [hD]
      simp [φDiff, and_assoc]
    by_contra hne
    have haL' : Mem M a L' := by
      rcases hv₁ with ⟨p, hpf, hkp⟩
      obtain ⟨x, _, hxL', hkp'⟩ := hf₁.1.1 p hpf
      exact (kpair_inj hkp hkp').1 ▸ hxL'
    obtain ⟨m, hmD, hmin⟩ :=
      hR_ord_wf D (fun x hx => ((hD_mem x).mp hx).1)
        ⟨a, (hD_mem a).mpr ⟨haL', v₁, v₂, hv₁, hv₂, hne⟩⟩
    rcases (hD_mem m).mp hmD with ⟨_, u₁, u₂, hu₁, hu₂, hune⟩
    apply hune
    apply zf_ext d.zf
    intro z
    rw [hf₁.2.2 m u₁ hu₁ z, hf₂.2.2 m u₂ hu₂ z]
    constructor
    · rintro ⟨c, hcL', hcm, hcz1⟩
      obtain ⟨w, hcw2⟩ := hf₂.2.1 m c ⟨u₂, hu₂⟩ hcL' hcm
      have hzw : z = w := by
        by_contra hzwne
        exact hmin c hcL' hcm ((hD_mem c).mpr ⟨hcL', z, w, hcz1, hcw2, hzwne⟩)
      exact ⟨c, hcL', hcm, hzw ▸ hcw2⟩
    · rintro ⟨c, hcL', hcm, hcz2⟩
      obtain ⟨w, hcw1⟩ := hf₁.2.1 m c ⟨u₁, hu₁⟩ hcL' hcm
      have hzw : w = z := by
        by_contra hzwne
        exact hmin c hcL' hcm ((hD_mem c).mpr ⟨hcL', w, z, hcw1, hcz2, hzwne⟩)
      exact ⟨c, hcL', hcm, hzw.symm ▸ hcw1⟩
  -- Define Good = {a ∈ L' | ∃ f, IsApprox L' R_ord f ∧ InDom f a}
  let φGood : BF 3 :=
    (fIsApprox (1 : Fin 3).castSucc (2 : Fin 3).castSucc (Fin.last 3) ⊓
      fDom (Fin.last 3) (0 : Fin 3).castSucc).ex
  obtain ⟨Good, hGood_raw⟩ := zf_sep d.zf φGood ![L', R_ord] L'
  have hGood : ∀ a : M, Mem M a Good ↔
      Mem M a L' ∧ ∃ f : M, IsApprox M L' R_ord f ∧ InDom M f a := by
    intro a
    rw [hGood_raw]
    simp [φGood]
  -- Define π_graph via Replacement on Good
  let φPi : BF 4 :=
    (fKPair (0 : Fin 4).castSucc (Fin.last 4) (1 : Fin 4).castSucc ⊓
      (fIsApprox (2 : Fin 4).castSucc.castSucc (3 : Fin 4).castSucc.castSucc (Fin.last 5) ⊓
        fRel (Fin.last 5) (0 : Fin 4).castSucc.castSucc (Fin.last 4).castSucc).ex).ex
  have hPi_fun : ∀ a : M, Mem M a Good → ∀ p₁ p₂ : M,
      φPi.Realize Empty.elim (Fin.cons a (Fin.cons p₁ ![L', R_ord])) →
      φPi.Realize Empty.elim (Fin.cons a (Fin.cons p₂ ![L', R_ord])) → p₁ = p₂ := by
    intro a _ p₁ p₂ h1 h2
    have hr1 : ∃ v₁ : M, IsKPair M a v₁ p₁ ∧
        ∃ f₁ : M, IsApprox M L' R_ord f₁ ∧ RelApp M f₁ a v₁ := by
      simpa [φPi] using h1
    have hr2 : ∃ v₂ : M, IsKPair M a v₂ p₂ ∧
        ∃ f₂ : M, IsApprox M L' R_ord f₂ ∧ RelApp M f₂ a v₂ := by
      simpa [φPi] using h2
    rcases hr1 with ⟨v₁, hkp1, f₁, hf₁, hrf₁⟩
    rcases hr2 with ⟨v₂, hkp2, f₂, hf₂, hrf₂⟩
    have hv : v₁ = v₂ := hcohere f₁ f₂ hf₁ hf₂ a v₁ v₂ hrf₁ hrf₂
    rw [hv] at hkp1
    exact kpair_unique d.zf hkp1 hkp2
  obtain ⟨π, hπ_raw⟩ := zf_repl d.zf φPi ![L', R_ord] Good hPi_fun
  have hπ_mem : ∀ p : M, Mem M p π ↔
      ∃ a v : M, Mem M a Good ∧ IsKPair M a v p ∧
        ∃ f : M, IsApprox M L' R_ord f ∧ RelApp M f a v := by
    intro p
    rw [hπ_raw]
    simp [φPi]
  have hπ_rel : ∀ a v : M, RelApp M π a v ↔
      Mem M a L' ∧ ∃ f : M, IsApprox M L' R_ord f ∧ RelApp M f a v := by
    intro a v
    constructor
    · rintro ⟨p, hpπ, hkp⟩
      obtain ⟨a', v', ha'G, hkp', f, hf, hrf⟩ := (hπ_mem p).mp hpπ
      obtain ⟨rfl, rfl⟩ := kpair_inj hkp hkp'
      exact ⟨((hGood a).mp ha'G).1, f, hf, hrf⟩
    · rintro ⟨haL', f, hf, hrf⟩
      obtain ⟨p, hkp⟩ := zf_kpair d.zf a v
      exact ⟨p, (hπ_mem p).mpr ⟨a, v, (hGood a).mpr ⟨haL', f, hf, v, hrf⟩, hkp, f, hf, hrf⟩, hkp⟩
  have hπ_approx : IsApprox M L' R_ord π := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hpπ
      obtain ⟨a, v, haG, hkp, _⟩ := (hπ_mem p).mp hpπ
      exact ⟨a, v, ((hGood a).mp haG).1, hkp⟩
    · intro a v₁ v₂ h1 h2
      obtain ⟨_, f₁, hf₁, hrf₁⟩ := (hπ_rel a v₁).mp h1
      obtain ⟨_, f₂, hf₂, hrf₂⟩ := (hπ_rel a v₂).mp h2
      exact hcohere f₁ f₂ hf₁ hf₂ a v₁ v₂ hrf₁ hrf₂
    · intro x c ⟨v, hxv⟩ hcL' hcx
      obtain ⟨_, f, hf, hrf⟩ := (hπ_rel x v).mp hxv
      obtain ⟨w, hcw⟩ := hf.2.1 x c ⟨v, hrf⟩ hcL' hcx
      exact ⟨w, (hπ_rel c w).mpr ⟨hcL', f, hf, hcw⟩⟩
    · intro x v hxv z
      obtain ⟨_, f, hf, hrf⟩ := (hπ_rel x v).mp hxv
      rw [hf.2.2 x v hrf z]
      constructor
      · rintro ⟨c, hcL', hcx, hcz⟩
        exact ⟨c, hcL', hcx, (hπ_rel c z).mpr ⟨hcL', f, hf, hcz⟩⟩
      · rintro ⟨c, hcL', hcx, hczπ⟩
        obtain ⟨_, g, hg, hczg⟩ := (hπ_rel c z).mp hczπ
        obtain ⟨w, hcw⟩ := hf.2.1 x c ⟨v, hrf⟩ hcL' hcx
        have hzw : z = w := hcohere g f hg hf c z w hczg hcw
        exact ⟨c, hcL', hcx, hzw ▸ hcw⟩
  -- Prove Good = L'
  have hGood_all : ∀ a : M, Mem M a L' → Mem M a Good := by
    intro a haL'
    by_contra haG
    obtain ⟨D, hD⟩ := zf_sdiff d.zf L' Good
    obtain ⟨a0, ha0D, ha0_min⟩ :=
      hR_ord_wf D (fun x hx => ((hD x).mp hx).1) ⟨a, (hD a).mpr ⟨haL', haG⟩⟩
    rcases (hD a0).mp ha0D with ⟨ha0L', ha0nG⟩
    -- Form C0 = {c ∈ L' | RelApp R_ord c a0}
    let φPred : BF 3 := fRel (1 : Fin 3) 0 2
    obtain ⟨C0, hC0⟩ := zf_sep d.zf φPred ![R_ord, a0] L'
    have hC0_mem : ∀ c : M, Mem M c C0 ↔ Mem M c L' ∧ RelApp M R_ord c a0 := by
      intro c
      simpa [φPred] using hC0 c
    -- Form v0 = {z | ∃ c ∈ C0, RelApp π c z} via Replacement
    let φImg : BF 3 := fRel (2 : Fin 3) 0 1
    have hImg_fun : ∀ c : M, Mem M c C0 → ∀ z₁ z₂ : M,
        φImg.Realize Empty.elim (Fin.cons c (Fin.cons z₁ ![π])) →
        φImg.Realize Empty.elim (Fin.cons c (Fin.cons z₂ ![π])) → z₁ = z₂ := by
      intro c _ z₁ z₂ h1 h2
      exact hπ_approx.1.2 c z₁ z₂ (by simpa [φImg] using h1) (by simpa [φImg] using h2)
    obtain ⟨v0, hv0_raw⟩ := zf_repl d.zf φImg ![π] C0 hImg_fun
    have hv0 : ∀ z : M, Mem M z v0 ↔
        ∃ c : M, Mem M c L' ∧ RelApp M R_ord c a0 ∧ RelApp M π c z := by
      intro z
      rw [hv0_raw]
      simp [φImg, hC0_mem, and_assoc]
    -- Extend π by (a0, v0)
    obtain ⟨p0, hp0⟩ := zf_kpair d.zf a0 v0
    obtain ⟨sp0, hsp0⟩ := zf_sing d.zf p0
    obtain ⟨π', hπ'⟩ := zf_binUnion d.zf π sp0
    have hπ'_rel : ∀ x v : M, RelApp M π' x v ↔ RelApp M π x v ∨ (x = a0 ∧ v = v0) := by
      intro x v
      constructor
      · rintro ⟨p, hpπ', hkp⟩
        rcases (hπ' p).mp hpπ' with hpπ | hpsp
        · exact Or.inl ⟨p, hpπ, hkp⟩
        · have hpeq : p = p0 := (hsp0 p).mp hpsp
          rw [hpeq] at hkp
          exact Or.inr (kpair_inj hkp hp0)
      · rintro (⟨p, hpπ, hkp⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, (hπ' p).mpr (Or.inl hpπ), hkp⟩
        · exact ⟨p0, (hπ' p0).mpr (Or.inr ((hsp0 p0).mpr rfl)), hp0⟩
    have ha0_not_dom : ¬ InDom M π a0 := by
      rintro ⟨v, hv⟩
      exact ha0nG ((hGood a0).mpr ⟨ha0L', π, hπ_approx, v, hv⟩)
    have hπ'_approx : IsApprox M L' R_ord π' := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro p hpπ'
        rcases (hπ' p).mp hpπ' with hpπ | hpsp
        · exact hπ_approx.1.1 p hpπ
        · exact ⟨a0, v0, ha0L', ((hsp0 p).mp hpsp).symm ▸ hp0⟩
      · intro x v₁ v₂ h1 h2
        rcases (hπ'_rel x v₁).mp h1 with h1 | ⟨rfl, rfl⟩ <;>
          rcases (hπ'_rel x v₂).mp h2 with h2 | ⟨heq, rfl⟩
        · exact hπ_approx.1.2 x v₁ v₂ h1 h2
        · subst heq; exact False.elim (ha0_not_dom ⟨v₁, h1⟩)
        · exact False.elim (ha0_not_dom ⟨v₂, h2⟩)
        · rfl
      · intro x c ⟨v, hxv⟩ hcL' hcx
        rcases (hπ'_rel x v).mp hxv with hxvπ | ⟨rfl, rfl⟩
        · obtain ⟨w, hcw⟩ := hπ_approx.2.1 x c ⟨v, hxvπ⟩ hcL' hcx
          exact ⟨w, (hπ'_rel c w).mpr (Or.inl hcw)⟩
        · have hcG : Mem M c Good := by
            by_contra hcnG
            exact ha0_min c hcL' hcx ((hD c).mpr ⟨hcL', hcnG⟩)
          obtain ⟨_, f, hf, w, hcw⟩ := (hGood c).mp hcG
          exact ⟨w, (hπ'_rel c w).mpr (Or.inl ((hπ_rel c w).mpr ⟨hcL', f, hf, hcw⟩))⟩
      · intro x v hxv z
        rcases (hπ'_rel x v).mp hxv with hxvπ | ⟨rfl, rfl⟩
        · rw [hπ_approx.2.2 x v hxvπ z]
          constructor
          · rintro ⟨c, hcL', hcx, hcz⟩
            exact ⟨c, hcL', hcx, (hπ'_rel c z).mpr (Or.inl hcz)⟩
          · rintro ⟨c, hcL', hcx, hcz'⟩
            rcases (hπ'_rel c z).mp hcz' with hcz | ⟨rfl, rfl⟩
            · exact ⟨c, hcL', hcx, hcz⟩
            · exact False.elim (ha0_not_dom (hπ_approx.2.1 x c ⟨v, hxvπ⟩ hcL' hcx))
        · rw [hv0 z]
          constructor
          · rintro ⟨c, hcL', hca0, hcz⟩
            exact ⟨c, hcL', hca0, (hπ'_rel c z).mpr (Or.inl hcz)⟩
          · rintro ⟨c, hcL', hca0, hcz'⟩
            rcases (hπ'_rel c z).mp hcz' with hcz | ⟨rfl, rfl⟩
            · exact ⟨c, hcL', hca0, hcz⟩
            · -- c = a0 and RelApp R_ord a0 a0: impossible by not_mem_self!
              obtain ⟨lc, hlcL, hlc_eq⟩ := (hL' c).mp hcL'
              obtain ⟨xc, hxcV, hlc⟩ := (hL lc).mp hlcL
              rw [hlc_eq] at hca0
              exact False.elim (not_mem_self d.zf xc ((hR_ord_iff hxcV hxcV hlc hlc).mp hca0))
    exact ha0nG ((hGood a0).mpr
      ⟨ha0L', π', hπ'_approx, v0, (hπ'_rel a0 v0).mpr (Or.inr ⟨rfl, rfl⟩)⟩)
  -- Totality and injectivity of π on L'
  have hπ_tot : ∀ a : M, Mem M a L' → ∃ v : M, RelApp M π a v := by
    intro a haL'
    obtain ⟨_, f, hf, v, hv⟩ := (hGood a).mp (hGood_all a haL')
    exact ⟨v, (hπ_rel a v).mpr ⟨haL', f, hf, hv⟩⟩
  have hπ_inj : ∀ a b v : M, Mem M a L' → Mem M b L' →
      RelApp M π a v → RelApp M π b v → a = b := by
    let φInj : BF 3 :=
      (fMem (Fin.last 3).castSucc (1 : Fin 3).castSucc.castSucc ⊓
        (fEq (0 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc).not ⊓
        fRel (2 : Fin 3).castSucc.castSucc (0 : Fin 3).castSucc.castSucc (Fin.last 4) ⊓
        fRel (2 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc (Fin.last 4)).ex.ex
    obtain ⟨D, hD⟩ := zf_sep d.zf φInj ![L', π] L'
    have hD_mem : ∀ x : M, Mem M x D ↔
        Mem M x L' ∧ ∃ b v : M, Mem M b L' ∧ x ≠ b ∧ RelApp M π x v ∧ RelApp M π b v := by
      intro x
      rw [hD]
      simp [φInj, and_assoc]
    intro a b v haL' hbL' hav hbv
    by_contra hne
    obtain ⟨m, hmD, hmin⟩ :=
      hR_ord_wf D (fun x hx => ((hD_mem x).mp hx).1)
        ⟨a, (hD_mem a).mpr ⟨haL', b, v, hbL', hne, hav, hbv⟩⟩
    rcases (hD_mem m).mp hmD with ⟨hmL', b', u, hb'L', hmb', hmu, hb'u⟩
    apply hmb'
    apply hR_ord_ext m b' hmL' hb'L'
    intro c hcL'
    constructor
    · intro hcm
      obtain ⟨w, hcw⟩ := hπ_tot c hcL'
      have hwu : Mem M w u := (hπ_approx.2.2 m u hmu w).mpr ⟨c, hcL', hcm, hcw⟩
      obtain ⟨c', hc'L', hc'b', hc'w⟩ := (hπ_approx.2.2 b' u hb'u w).mp hwu
      have hcc' : c = c' := by
        by_contra hcc'ne
        exact hmin c hcL' hcm ((hD_mem c).mpr ⟨hcL', c', w, hc'L', hcc'ne, hcw, hc'w⟩)
      exact hcc' ▸ hc'b'
    · intro hcb'
      obtain ⟨w, hcw⟩ := hπ_tot c hcL'
      have hwu : Mem M w u := (hπ_approx.2.2 b' u hb'u w).mpr ⟨c, hcL', hcb', hcw⟩
      obtain ⟨c', hc'L', hc'm, hc'w⟩ := (hπ_approx.2.2 m u hmu w).mp hwu
      have hc'c : c' = c := by
        by_contra hcc'ne
        exact hmin c' hc'L' hc'm ((hD_mem c').mpr ⟨hc'L', c, w, hcL', hcc'ne, hc'w, hcw⟩)
      exact hc'c ▸ hc'm
  -- Form T = ran(π) via Replacement on L'
  let φRan : BF 3 := fRel (2 : Fin 3) 0 1
  have hRan_fun : ∀ a : M, Mem M a L' → ∀ t₁ t₂ : M,
      φRan.Realize Empty.elim (Fin.cons a (Fin.cons t₁ ![π])) →
      φRan.Realize Empty.elim (Fin.cons a (Fin.cons t₂ ![π])) → t₁ = t₂ := by
    intro a _ t₁ t₂ h1 h2
    exact hπ_approx.1.2 a t₁ t₂ (by simpa [φRan] using h1) (by simpa [φRan] using h2)
  obtain ⟨T, hT_raw⟩ := zf_repl d.zf φRan ![π] L' hRan_fun
  have hT_mem : ∀ t : M, Mem M t T ↔ ∃ a : M, Mem M a L' ∧ RelApp M π a t := by
    intro t
    rw [hT_raw]
    simp [φRan]
  have hT_trans : IsTransitive M T := by
    intro t z hzt htT
    obtain ⟨a, _, hat⟩ := (hT_mem t).mp htT
    obtain ⟨c, hcL', _, hcz⟩ := (hπ_approx.2.2 a t hat z).mp hzt
    exact (hT_mem z).mpr ⟨c, hcL', hcz⟩
  -- Form H_bij = G_bij ∘ π⁻¹ ⊆ T × Vα1
  obtain ⟨C_TV, hC_TV⟩ := zf_cartProd d.zf T d.Vα1
  let φH : BF 4 :=
    (fKPair (Fin.last 4).castSucc.castSucc (Fin.last 5).castSucc
        (0 : Fin 4).castSucc.castSucc.castSucc ⊓
      fMem (Fin.last 6) (1 : Fin 4).castSucc.castSucc.castSucc ⊓
      fRel (2 : Fin 4).castSucc.castSucc.castSucc (Fin.last 6) (Fin.last 4).castSucc.castSucc ⊓
      fRel (3 : Fin 4).castSucc.castSucc.castSucc (Fin.last 6) (Fin.last 5).castSucc).ex.ex.ex
  obtain ⟨H_bij, hH_raw⟩ := zf_sep d.zf φH ![L', π, G_bij] C_TV
  have hH_rel : ∀ t v : M, RelApp M H_bij t v ↔
      Mem M t T ∧ Mem M v d.Vα1 ∧ ∃ a : M, Mem M a L' ∧ RelApp M π a t ∧ RelApp M G_bij a v := by
    intro t v
    constructor
    · rintro ⟨p, hpH, hkp⟩
      rcases (hH_raw p).mp hpH with ⟨hpC, hφ⟩
      obtain ⟨t₁, v₁, ht₁, hv₁, hkp₁⟩ := (hC_TV p).mp hpC
      obtain ⟨rfl, rfl⟩ := kpair_inj hkp hkp₁
      have hr : ∃ t₂ v₂ a : M, IsKPair M t₂ v₂ p ∧ Mem M a L' ∧
          RelApp M π a t₂ ∧ RelApp M G_bij a v₂ := by
        simpa [φH, and_assoc] using hφ
      rcases hr with ⟨t₂, v₂, a, hkp₂, ha, hπa, hGa⟩
      obtain ⟨rfl, rfl⟩ := kpair_inj hkp hkp₂
      exact ⟨ht₁, hv₁, a, ha, hπa, hGa⟩
    · rintro ⟨ht, hv, a, ha, hπa, hGa⟩
      obtain ⟨p, hkp⟩ := zf_kpair d.zf t v
      refine ⟨p, (hH_raw p).mpr ⟨(hC_TV p).mpr ⟨t, v, ht, hv, hkp⟩, ?_⟩, hkp⟩
      simp [φH, and_assoc]
      exact ⟨t, v, hkp, a, ha, hπa, hGa⟩
  have hH_tot : ∀ t : M, Mem M t T → ∃ v : M, Mem M v d.Vα1 ∧ RelApp M H_bij t v := by
    intro t htT
    obtain ⟨a, haL', hat⟩ := (hT_mem t).mp htT
    obtain ⟨lx, hlxL, rfl⟩ := (hL' a).mp haL'
    obtain ⟨x, hxV, hlx⟩ := (hL lx).mp hlxL
    exact ⟨d.j x, d.hj_maps x hxV,
      (hH_rel t (d.j x)).mpr ⟨htT, d.hj_maps x hxV, d.j lx, haL', hat, (hG_iff hxV hlx).mpr rfl⟩⟩
  have hH_fun : ∀ t v₁ v₂ : M, RelApp M H_bij t v₁ → RelApp M H_bij t v₂ → v₁ = v₂ := by
    intro t v₁ v₂ h1 h2
    obtain ⟨_, _, a₁, ha₁, hπ1, hG1⟩ := (hH_rel t v₁).mp h1
    obtain ⟨_, _, a₂, ha₂, hπ2, hG2⟩ := (hH_rel t v₂).mp h2
    have ha : a₁ = a₂ := hπ_inj a₁ a₂ t ha₁ ha₂ hπ1 hπ2
    subst ha
    obtain ⟨lx, hlxL, rfl⟩ := (hL' a₁).mp ha₁
    obtain ⟨x, hxV, hlx⟩ := (hL lx).mp hlxL
    rw [(hG_iff hxV hlx).mp hG1, (hG_iff hxV hlx).mp hG2]
  have hH_inj : ∀ t₁ t₂ v : M, RelApp M H_bij t₁ v → RelApp M H_bij t₂ v → t₁ = t₂ := by
    intro t₁ t₂ v h1 h2
    obtain ⟨_, _, a₁, ha₁, hπ1, hG1⟩ := (hH_rel t₁ v).mp h1
    obtain ⟨_, _, a₂, ha₂, hπ2, hG2⟩ := (hH_rel t₂ v).mp h2
    obtain ⟨l1, hl1L, rfl⟩ := (hL' a₁).mp ha₁
    obtain ⟨x1, hx1V, hl1⟩ := (hL l1).mp hl1L
    obtain ⟨l2, hl2L, rfl⟩ := (hL' a₂).mp ha₂
    obtain ⟨x2, hx2V, hl2⟩ := (hL l2).mp hl2L
    have hv1 : v = d.j x1 := (hG_iff hx1V hl1).mp hG1
    have hv2 : v = d.j x2 := (hG_iff hx2V hl2).mp hG2
    have hx : x1 = x2 := d.hj_inj x1 x2 hx1V hx2V (hv1.symm.trans hv2)
    rw [hx] at hl1
    have hl : l1 = l2 := kpair_unique d.zf hl1 hl2
    rw [hl] at hπ1
    exact hπ_approx.1.2 (d.j l2) t₁ t₂ hπ1 hπ2
  have hH_surj : ∀ v : M, Mem M v d.Vα1 → ∃ t : M, Mem M t T ∧ RelApp M H_bij t v := by
    intro v hvVα1
    obtain ⟨x, hxV, rfl⟩ := d.hj_surj v hvVα1
    obtain ⟨lx, hlx⟩ := zf_kpair d.zf e0 x
    have hlxL' : Mem M (d.j lx) L' := (hL' _).mpr ⟨lx, (hL lx).mpr ⟨x, hxV, hlx⟩, rfl⟩
    obtain ⟨t, ht⟩ := hπ_tot (d.j lx) hlxL'
    have htT : Mem M t T := (hT_mem t).mpr ⟨d.j lx, hlxL', ht⟩
    exact ⟨t, htT, (hH_rel t (d.j x)).mpr
      ⟨htT, hvVα1, d.j lx, hlxL', ht, (hG_iff hxV hlx).mpr rfl⟩⟩
  -- External isomorphism PhiRel : Vα ≃ T
  let PhiRel : M → M → Prop :=
    fun x t => Mem M x d.Vα ∧ ∃ lx : M, IsKPair M e0 x lx ∧ RelApp M π (d.j lx) t
  have hPhi_in_T : ∀ {x t : M}, PhiRel x t → Mem M t T := by
    rintro x t ⟨hxV, lx, hlx, hπx⟩
    exact (hT_mem t).mpr ⟨d.j lx, (hL' _).mpr ⟨lx, (hL lx).mpr ⟨x, hxV, hlx⟩, rfl⟩, hπx⟩
  have hPhi_tot : ∀ x : M, Mem M x d.Vα → ∃ t : M, Mem M t T ∧ PhiRel x t := by
    intro x hxV
    obtain ⟨lx, hlx⟩ := zf_kpair d.zf e0 x
    have hlxL' : Mem M (d.j lx) L' := (hL' _).mpr ⟨lx, (hL lx).mpr ⟨x, hxV, hlx⟩, rfl⟩
    obtain ⟨t, ht⟩ := hπ_tot (d.j lx) hlxL'
    exact ⟨t, (hT_mem t).mpr ⟨d.j lx, hlxL', ht⟩, hxV, lx, hlx, ht⟩
  have hPhi_surj : ∀ t : M, Mem M t T → ∃ x : M, Mem M x d.Vα ∧ PhiRel x t := by
    intro t htT
    obtain ⟨a, haL', hat⟩ := (hT_mem t).mp htT
    obtain ⟨lx, hlxL, rfl⟩ := (hL' a).mp haL'
    obtain ⟨x, hxV, hlx⟩ := (hL lx).mp hlxL
    exact ⟨x, hxV, hxV, lx, hlx, hat⟩
  have hPhi_fun : ∀ {x t₁ t₂ : M}, PhiRel x t₁ → PhiRel x t₂ → t₁ = t₂ := by
    rintro x t₁ t₂ ⟨_, l1, hl1, hπ1⟩ ⟨_, l2, hl2, hπ2⟩
    rw [kpair_unique d.zf hl1 hl2] at hπ1
    exact hπ_approx.1.2 (d.j l2) t₁ t₂ hπ1 hπ2
  have hPhi_inj : ∀ {x₁ x₂ t : M}, PhiRel x₁ t → PhiRel x₂ t → x₁ = x₂ := by
    rintro x₁ x₂ t ⟨hx1, l1, hl1, hπ1⟩ ⟨hx2, l2, hl2, hπ2⟩
    have hl1L' : Mem M (d.j l1) L' := (hL' _).mpr ⟨l1, (hL l1).mpr ⟨x₁, hx1, hl1⟩, rfl⟩
    have hl2L' : Mem M (d.j l2) L' := (hL' _).mpr ⟨l2, (hL l2).mpr ⟨x₂, hx2, hl2⟩, rfl⟩
    have hjl : d.j l1 = d.j l2 := hπ_inj (d.j l1) (d.j l2) t hl1L' hl2L' hπ1 hπ2
    have hl : l1 = l2 := d.hj_inj l1 l2
      (hL_sub l1 ((hL l1).mpr ⟨x₁, hx1, hl1⟩))
      (hL_sub l2 ((hL l2).mpr ⟨x₂, hx2, hl2⟩)) hjl
    rw [hl] at hl1
    exact (kpair_inj hl1 hl2).2
  have hPhi_mem : ∀ {x y tx ty : M}, PhiRel x tx → PhiRel y ty → (Mem M x y ↔ Mem M tx ty) := by
    rintro x y tx ty ⟨hxV, lx, hlx, hπx⟩ ⟨hyV, ly, hly, hπy⟩
    have hlxL' : Mem M (d.j lx) L' := (hL' _).mpr ⟨lx, (hL lx).mpr ⟨x, hxV, hlx⟩, rfl⟩
    rw [hπ_approx.2.2 (d.j ly) ty hπy tx]
    constructor
    · intro hxy
      exact ⟨d.j lx, hlxL', (hR_ord_iff hxV hyV hlx hly).mpr hxy, hπx⟩
    · rintro ⟨c, hcL', hcy, hctx⟩
      have hclx : c = d.j lx := hπ_inj c (d.j lx) tx hcL' hlxL' hctx hπx
      rw [hclx] at hcy
      exact (hR_ord_iff hxV hyV hlx hly).mp hcy
  have hPhi_sub : ∀ {x y tx ty : M}, PhiRel x tx → PhiRel y ty →
      (IsSub M x y ↔ IsSub M tx ty) := by
    intro x y tx ty hPx hPy
    constructor
    · intro hxy u hu
      have huT : Mem M u T := hT_trans tx u hu (hPhi_in_T hPx)
      obtain ⟨z, _, hPz⟩ := hPhi_surj u huT
      exact (hPhi_mem hPz hPy).mp (hxy z ((hPhi_mem hPz hPx).mpr hu))
    · intro htxty z hz
      have hzV : Mem M z d.Vα := hVα_trans x z hz hPx.1
      obtain ⟨u, _, hPz⟩ := hPhi_tot z hzV
      exact (hPhi_mem hPz hPy).mpr (htxty u ((hPhi_mem hPz hPx).mp hz))
  have hPhi_sing : ∀ {a s ta ts : M}, PhiRel a ta → PhiRel s ts →
      (IsSing M a s ↔ IsSing M ta ts) := by
    intro a s ta ts hPa hPs
    constructor
    · intro hs u
      constructor
      · intro hu
        have huT : Mem M u T := hT_trans ts u hu (hPhi_in_T hPs)
        obtain ⟨z, _, hPz⟩ := hPhi_surj u huT
        have hza : z = a := (hs z).mp ((hPhi_mem hPz hPs).mpr hu)
        exact hPhi_fun (hza ▸ hPz) hPa
      · rintro rfl
        exact (hPhi_mem hPa hPs).mp ((hs a).mpr rfl)
    · intro hts z
      constructor
      · intro hz
        have hzV : Mem M z d.Vα := hVα_trans s z hz hPs.1
        obtain ⟨u, _, hPz⟩ := hPhi_tot z hzV
        have huta : u = ta := (hts u).mp ((hPhi_mem hPz hPs).mp hz)
        exact hPhi_inj (huta ▸ hPz) hPa
      · rintro rfl
        exact (hPhi_mem hPa hPs).mpr ((hts ta).mpr rfl)
  have hPhi_pair : ∀ {a b p ta tb tp : M}, PhiRel a ta → PhiRel b tb → PhiRel p tp →
      (IsPair M a b p ↔ IsPair M ta tb tp) := by
    intro a b p ta tb tp hPa hPb hPp
    constructor
    · intro hp u
      constructor
      · intro hu
        have huT : Mem M u T := hT_trans tp u hu (hPhi_in_T hPp)
        obtain ⟨z, _, hPz⟩ := hPhi_surj u huT
        rcases (hp z).mp ((hPhi_mem hPz hPp).mpr hu) with rfl | rfl
        · exact Or.inl (hPhi_fun hPz hPa)
        · exact Or.inr (hPhi_fun hPz hPb)
      · rintro (rfl | rfl)
        · exact (hPhi_mem hPa hPp).mp ((hp a).mpr (Or.inl rfl))
        · exact (hPhi_mem hPb hPp).mp ((hp b).mpr (Or.inr rfl))
    · intro htp z
      constructor
      · intro hz
        have hzV : Mem M z d.Vα := hVα_trans p z hz hPp.1
        obtain ⟨u, _, hPz⟩ := hPhi_tot z hzV
        rcases (htp u).mp ((hPhi_mem hPz hPp).mp hz) with rfl | rfl
        · exact Or.inl (hPhi_inj hPz hPa)
        · exact Or.inr (hPhi_inj hPz hPb)
      · rintro (rfl | rfl)
        · exact (hPhi_mem hPa hPp).mpr ((htp ta).mpr (Or.inl rfl))
        · exact (hPhi_mem hPb hPp).mpr ((htp tb).mpr (Or.inr rfl))
  have hPhi_kpair : ∀ {a b p ta tb tp : M}, PhiRel a ta → PhiRel b tb → PhiRel p tp →
      (IsKPair M a b p ↔ IsKPair M ta tb tp) := by
    intro a b p ta tb tp hPa hPb hPp
    constructor
    · rintro ⟨s, q, hs, hq, hsq⟩
      have hsV : Mem M s d.Vα := hVα_trans p s ((hsq s).mpr (Or.inl rfl)) hPp.1
      have hqV : Mem M q d.Vα := hVα_trans p q ((hsq q).mpr (Or.inr rfl)) hPp.1
      obtain ⟨ts, _, hPs⟩ := hPhi_tot s hsV
      obtain ⟨tq, _, hPq⟩ := hPhi_tot q hqV
      exact ⟨ts, tq, (hPhi_sing hPa hPs).mp hs, (hPhi_pair hPa hPb hPq).mp hq,
        (hPhi_pair hPs hPq hPp).mp hsq⟩
    · rintro ⟨ts, tq, hts, htq, htsq⟩
      have htsT : Mem M ts T := hT_trans tp ts ((htsq ts).mpr (Or.inl rfl)) (hPhi_in_T hPp)
      have htqT : Mem M tq T := hT_trans tp tq ((htsq tq).mpr (Or.inr rfl)) (hPhi_in_T hPp)
      obtain ⟨s, _, hPs⟩ := hPhi_surj ts htsT
      obtain ⟨q, _, hPq⟩ := hPhi_surj tq htqT
      exact ⟨s, q, (hPhi_sing hPa hPs).mpr hts, (hPhi_pair hPa hPb hPq).mpr htq,
        (hPhi_pair hPs hPq hPp).mpr htsq⟩
  have hPhi_trans : ∀ {x tx : M}, PhiRel x tx → (IsTransitive M x ↔ IsTransitive M tx) := by
    intro x tx hPx
    constructor
    · intro htr u w hwu hutx
      have huT : Mem M u T := hT_trans tx u hutx (hPhi_in_T hPx)
      have hwT : Mem M w T := hT_trans u w hwu huT
      obtain ⟨y, _, hPy⟩ := hPhi_surj u huT
      obtain ⟨z, _, hPz⟩ := hPhi_surj w hwT
      exact (hPhi_mem hPz hPx).mp
        (htr y z ((hPhi_mem hPz hPy).mpr hwu) ((hPhi_mem hPy hPx).mpr hutx))
    · intro htr y z hzy hyx
      have hyV : Mem M y d.Vα := hVα_trans x y hyx hPx.1
      have hzV : Mem M z d.Vα := hVα_trans y z hzy hyV
      obtain ⟨u, _, hPy⟩ := hPhi_tot y hyV
      obtain ⟨w, _, hPz⟩ := hPhi_tot z hzV
      exact (hPhi_mem hPz hPx).mpr (htr u w ((hPhi_mem hPz hPy).mp hzy) ((hPhi_mem hPy hPx).mp hyx))
  have hPhi_ord : ∀ {x tx : M}, PhiRel x tx → (IsOrdinal M x ↔ IsOrdinal M tx) := by
    intro x tx hPx
    constructor
    · rintro ⟨htr, htrm, htri⟩
      refine ⟨(hPhi_trans hPx).mp htr, ?_, ?_⟩
      · intro u hu
        have huT : Mem M u T := hT_trans tx u hu (hPhi_in_T hPx)
        obtain ⟨y, _, hPy⟩ := hPhi_surj u huT
        exact (hPhi_trans hPy).mp (htrm y ((hPhi_mem hPy hPx).mpr hu))
      · intro u w hu hw
        have huT : Mem M u T := hT_trans tx u hu (hPhi_in_T hPx)
        have hwT : Mem M w T := hT_trans tx w hw (hPhi_in_T hPx)
        obtain ⟨y, _, hPy⟩ := hPhi_surj u huT
        obtain ⟨z, _, hPz⟩ := hPhi_surj w hwT
        rcases htri y z ((hPhi_mem hPy hPx).mpr hu) ((hPhi_mem hPz hPx).mpr hw) with hlt | rfl | hgt
        · exact Or.inl ((hPhi_mem hPy hPz).mp hlt)
        · exact Or.inr (Or.inl (hPhi_fun hPy hPz))
        · exact Or.inr (Or.inr ((hPhi_mem hPz hPy).mp hgt))
    · rintro ⟨htr, htrm, htri⟩
      refine ⟨(hPhi_trans hPx).mpr htr, ?_, ?_⟩
      · intro y hy
        have hyV : Mem M y d.Vα := hVα_trans x y hy hPx.1
        obtain ⟨u, _, hPy⟩ := hPhi_tot y hyV
        exact (hPhi_trans hPy).mpr (htrm u ((hPhi_mem hPy hPx).mp hy))
      · intro y z hy hz
        have hyV : Mem M y d.Vα := hVα_trans x y hy hPx.1
        have hzV : Mem M z d.Vα := hVα_trans x z hz hPx.1
        obtain ⟨u, _, hPy⟩ := hPhi_tot y hyV
        obtain ⟨w, _, hPz⟩ := hPhi_tot z hzV
        rcases htri u w ((hPhi_mem hPy hPx).mp hy) ((hPhi_mem hPz hPx).mp hz) with hlt | rfl | hgt
        · exact Or.inl ((hPhi_mem hPy hPz).mpr hlt)
        · exact Or.inr (Or.inl (hPhi_inj hPy hPz))
        · exact Or.inr (Or.inr ((hPhi_mem hPz hPy).mpr hgt))
  have hPhi_succ : ∀ {x s tx ts : M}, PhiRel x tx → PhiRel s ts →
      (IsSucc M x s ↔ IsSucc M tx ts) := by
    intro x s tx ts hPx hPs
    constructor
    · intro hs u
      constructor
      · intro hu
        have huT : Mem M u T := hT_trans ts u hu (hPhi_in_T hPs)
        obtain ⟨z, _, hPz⟩ := hPhi_surj u huT
        rcases (hs z).mp ((hPhi_mem hPz hPs).mpr hu) with hlt | rfl
        · exact Or.inl ((hPhi_mem hPz hPx).mp hlt)
        · exact Or.inr (hPhi_fun hPz hPx)
      · rintro (hlt | rfl)
        · have huT : Mem M u T := hT_trans tx u hlt (hPhi_in_T hPx)
          obtain ⟨z, _, hPz⟩ := hPhi_surj u huT
          exact (hPhi_mem hPz hPs).mp ((hs z).mpr (Or.inl ((hPhi_mem hPz hPx).mpr hlt)))
        · exact (hPhi_mem hPx hPs).mp ((hs x).mpr (Or.inr rfl))
    · intro hts z
      constructor
      · intro hz
        have hzV : Mem M z d.Vα := hVα_trans s z hz hPs.1
        obtain ⟨u, _, hPz⟩ := hPhi_tot z hzV
        rcases (hts u).mp ((hPhi_mem hPz hPs).mp hz) with hlt | rfl
        · exact Or.inl ((hPhi_mem hPz hPx).mpr hlt)
        · exact Or.inr (hPhi_inj hPz hPx)
      · rintro (hlt | rfl)
        · have hzV : Mem M z d.Vα := hVα_trans x z hlt hPx.1
          obtain ⟨u, _, hPz⟩ := hPhi_tot z hzV
          exact (hPhi_mem hPz hPs).mpr ((hts u).mpr (Or.inl ((hPhi_mem hPz hPx).mp hlt)))
        · exact (hPhi_mem hPx hPs).mpr ((hts tx).mpr (Or.inr rfl))
  -- Subset-closure of T: every M-subset of an element of T belongs to T!
  have hT_sub_closed : ∀ t Z : M, Mem M t T → IsSub M Z t → Mem M Z T := by
    intro t Z htT hZt
    let φPrePi : BF 3 :=
      (fMem (Fin.last 3) (2 : Fin 3).castSucc ⊓
        fRel (1 : Fin 3).castSucc (0 : Fin 3).castSucc (Fin.last 3)).ex
    obtain ⟨X', hX'⟩ := zf_sep d.zf φPrePi ![π, Z] L'
    have hX'_mem : ∀ a : M, Mem M a X' ↔ Mem M a L' ∧ ∃ z : M, Mem M z Z ∧ RelApp M π a z := by
      intro a
      rw [hX']
      simp [φPrePi]
    obtain ⟨X0, hX0⟩ := ax3_preimage d (Y := X')
    let φW : BF 3 :=
      (fKPair (1 : Fin 3).castSucc (0 : Fin 3).castSucc (Fin.last 3) ⊓
        fMem (Fin.last 3) (2 : Fin 3).castSucc).ex
    obtain ⟨W, hW_raw⟩ := zf_sep d.zf φW ![e0, X0] d.Vα
    have hW_mem : ∀ x : M, Mem M x W ↔ Mem M x d.Vα ∧ ∃ z : M, Mem M z Z ∧ PhiRel x z := by
      intro x
      rw [hW_raw]
      have hr : φW.Realize Empty.elim (Fin.cons x ![e0, X0]) ↔
          ∃ lx : M, IsKPair M e0 x lx ∧ Mem M lx X0 := by simp [φW]
      rw [hr]
      constructor
      · rintro ⟨hxV, lx, hlx, hlxX0⟩
        obtain ⟨_, z, hzZ, hπz⟩ := (hX'_mem (d.j lx)).mp ((hX0 lx).mp hlxX0).2
        exact ⟨hxV, z, hzZ, hxV, lx, hlx, hπz⟩
      · rintro ⟨hxV, z, hzZ, _, lx, hlx, hπz⟩
        have hlxL : Mem M lx L := (hL lx).mpr ⟨x, hxV, hlx⟩
        have hlxL' : Mem M (d.j lx) L' := (hL' _).mpr ⟨lx, hlxL, rfl⟩
        exact ⟨hxV, lx, hlx,
          (hX0 lx).mpr ⟨hL_sub lx hlxL, (hX'_mem (d.j lx)).mpr ⟨hlxL', z, hzZ, hπz⟩⟩⟩
    obtain ⟨xt, hxtV, hPxt⟩ := hPhi_surj t htT
    have hW_sub_xt : IsSub M W xt := by
      intro x hxW
      obtain ⟨_, z, hzZ, hPxz⟩ := (hW_mem x).mp hxW
      exact (hPhi_mem hPxz hPxt).mpr (hZt z hzZ)
    have hWV : Mem M W d.Vα := cumul_sub_closed hF hVα hxtV hW_sub_xt
    obtain ⟨tW, htWT, hPW⟩ := hPhi_tot W hWV
    have htWZ : tW = Z := by
      apply zf_ext d.zf
      intro z
      constructor
      · intro hztW
        have hzT : Mem M z T := hT_trans tW z hztW htWT
        obtain ⟨x, _, hPz⟩ := hPhi_surj z hzT
        have hxW : Mem M x W := (hPhi_mem hPz hPW).mpr hztW
        obtain ⟨_, z', hz'Z, hPz'⟩ := (hW_mem x).mp hxW
        exact (hPhi_fun hPz hPz') ▸ hz'Z
      · intro hzZ
        have hzT : Mem M z T := hT_trans t z (hZt z hzZ) htT
        obtain ⟨x, hxV, hPz⟩ := hPhi_surj z hzT
        have hxW : Mem M x W := (hW_mem x).mpr ⟨hxV, z, hzZ, hPz⟩
        exact (hPhi_mem hPz hPW).mp hxW
    exact htWZ ▸ htWT
  -- Transfer of `IsCumulFn` across `PhiRel` using subset-closure of `T`
  have hPhi_cumul : ∀ {δ Fδ δ' Fδ' : M}, PhiRel δ δ' → PhiRel Fδ Fδ' →
      IsCumulFn M δ Fδ → IsCumulFn M δ' Fδ' := by
    intro δ Fδ δ' Fδ' hPδ hPF hIs
    have hFδ'T : Mem M Fδ' T := hPhi_in_T hPF
    refine ⟨?_, ?_, ?_⟩
    · intro p' hp'
      have hp'T : Mem M p' T := hT_trans Fδ' p' hp' hFδ'T
      obtain ⟨p, _, hPp⟩ := hPhi_surj p' hp'T
      have hp : Mem M p Fδ := (hPhi_mem hPp hPF).mpr hp'
      obtain ⟨γ, v, hγδ, hkp⟩ := hIs.1 p hp
      have hγv := kpair_mem_of_trans hVα_trans hPp.1 hkp
      obtain ⟨γ', _, hPγ⟩ := hPhi_tot γ hγv.1
      obtain ⟨v', _, hPv⟩ := hPhi_tot v hγv.2
      refine ⟨γ', v', ?_, (hPhi_kpair hPγ hPv hPp).mp hkp⟩
      rcases hγδ with hlt | rfl
      · exact Or.inl ((hPhi_mem hPγ hPδ).mp hlt)
      · exact Or.inr (hPhi_fun hPγ hPδ)
    · intro γ' hγ'δ'
      have hγ'T : Mem M γ' T := by
        rcases hγ'δ' with hlt | rfl
        · exact hT_trans δ' γ' hlt (hPhi_in_T hPδ)
        · exact hPhi_in_T hPδ
      obtain ⟨γ, _, hPγ⟩ := hPhi_surj γ' hγ'T
      have hγδ : Mem M γ δ ∨ γ = δ := by
        rcases hγ'δ' with hlt | rfl
        · exact Or.inl ((hPhi_mem hPγ hPδ).mpr hlt)
        · exact Or.inr (hPhi_inj hPγ hPδ)
      obtain ⟨v, ⟨p, hpFδ, hkp⟩, hvuniq⟩ := hIs.2.1 γ hγδ
      have hpV : Mem M p d.Vα := hVα_trans Fδ p hpFδ hPF.1
      have hvV : Mem M v d.Vα := (kpair_mem_of_trans hVα_trans hpV hkp).2
      obtain ⟨p', _, hPp⟩ := hPhi_tot p hpV
      obtain ⟨v', _, hPv⟩ := hPhi_tot v hvV
      refine ⟨v', ⟨p', (hPhi_mem hPp hPF).mp hpFδ, (hPhi_kpair hPγ hPv hPp).mp hkp⟩, ?_⟩
      rintro v'' ⟨p'', hp''Fδ', hkp''⟩
      have hp''T : Mem M p'' T := hT_trans Fδ' p'' hp''Fδ' hFδ'T
      have hv''T : Mem M v'' T := (kpair_mem_of_trans hT_trans hp''T hkp'').2
      obtain ⟨p2, _, hPp2⟩ := hPhi_surj p'' hp''T
      obtain ⟨v2, _, hPv2⟩ := hPhi_surj v'' hv''T
      have hv2_eq : v2 = v :=
        hvuniq v2 ⟨p2, (hPhi_mem hPp2 hPF).mpr hp''Fδ', (hPhi_kpair hPγ hPv2 hPp2).mpr hkp''⟩
      exact hPhi_fun (hv2_eq ▸ hPv2) hPv
    · intro γ' v' p' hp'Fδ' hkp' z'
      have hp'T : Mem M p' T := hT_trans Fδ' p' hp'Fδ' hFδ'T
      have hγ'v'T := kpair_mem_of_trans hT_trans hp'T hkp'
      obtain ⟨p, _, hPp⟩ := hPhi_surj p' hp'T
      obtain ⟨γ, _, hPγ⟩ := hPhi_surj γ' hγ'v'T.1
      obtain ⟨v, _, hPv⟩ := hPhi_surj v' hγ'v'T.2
      have hpFδ : Mem M p Fδ := (hPhi_mem hPp hPF).mpr hp'Fδ'
      have hkp : IsKPair M γ v p := (hPhi_kpair hPγ hPv hPp).mpr hkp'
      constructor
      · intro hz'v'
        have hz'T : Mem M z' T := hT_trans v' z' hz'v' hγ'v'T.2
        obtain ⟨z, _, hPz⟩ := hPhi_surj z' hz'T
        obtain ⟨η, w, q, hηγ, hqFδ, hkq, hzw⟩ :=
          (hIs.2.2 γ v p hpFδ hkp z).mp ((hPhi_mem hPz hPv).mpr hz'v')
        have hqV : Mem M q d.Vα := hVα_trans Fδ q hqFδ hPF.1
        have hηwV := kpair_mem_of_trans hVα_trans hqV hkq
        obtain ⟨q', _, hPq⟩ := hPhi_tot q hqV
        obtain ⟨η', _, hPη⟩ := hPhi_tot η hηwV.1
        obtain ⟨w', _, hPw⟩ := hPhi_tot w hηwV.2
        exact ⟨η', w', q', (hPhi_mem hPη hPγ).mp hηγ, (hPhi_mem hPq hPF).mp hqFδ,
          (hPhi_kpair hPη hPw hPq).mp hkq, (hPhi_sub hPz hPw).mp hzw⟩
      · rintro ⟨η', w', q', hη'γ', hq'Fδ', hkq', hz'w'⟩
        have hq'T : Mem M q' T := hT_trans Fδ' q' hq'Fδ' hFδ'T
        have hη'w'T := kpair_mem_of_trans hT_trans hq'T hkq'
        have hz'T : Mem M z' T := hT_sub_closed w' z' hη'w'T.2 hz'w'
        obtain ⟨q, _, hPq⟩ := hPhi_surj q' hq'T
        obtain ⟨η, _, hPη⟩ := hPhi_surj η' hη'w'T.1
        obtain ⟨w, _, hPw⟩ := hPhi_surj w' hη'w'T.2
        obtain ⟨z, _, hPz⟩ := hPhi_surj z' hz'T
        have hzv : Mem M z v :=
          (hIs.2.2 γ v p hpFδ hkp z).mpr
            ⟨η, w, q, (hPhi_mem hPη hPγ).mpr hη'γ', (hPhi_mem hPq hPF).mpr hq'Fδ',
              (hPhi_kpair hPη hPw hPq).mpr hkq', (hPhi_sub hPz hPw).mpr hz'w'⟩
        exact (hPhi_mem hPz hPv).mp hzv
  -- ===========================================================================
  -- Section 6: Final Case Split & Cantor Contradiction
  -- ===========================================================================
  by_cases hTV : IsSub M T d.Vα
  · -- Case 1: T ⊆ Vα, so H_bij : T → Vα1 = 𝒫(Vα) contradicts Cantor!
    exact zf_cantor_surj d.zf hVα_pow hTV hH_surj (fun t v₁ v₂ _ h1 h2 => hH_fun t v₁ v₂ h1 h2)
  · -- Case 2: T ⊈ Vα, deduce α ∈ T, then Vα1 ∈ T, then 𝒫(Vα1) ⊆ T, contradicting Cantor!
    have hex_not : ∃ t0 : M, Mem M t0 T ∧ ¬ Mem M t0 d.Vα := by
      by_contra hnone
      apply hTV
      intro t ht
      by_contra hnt
      exact hnone ⟨t, ht, hnt⟩
    obtain ⟨t0, ht0T, ht0nV⟩ := hex_not
    obtain ⟨x0, hx0V, hPx0⟩ := hPhi_surj t0 ht0T
    obtain ⟨δ, w, hδα, hFw, hx0w⟩ := (cumul_mem_iff hF hVα x0).mp hx0V
    obtain ⟨Fδ, hFδ_is, hFδV, hFδ_mem⟩ := cumul_restrict_mem d.zf d.hlim hF hVα hδα
    have hδV : Mem M δ d.Vα :=
      cumul_ord_sub d.zf d.hlim.1 hF d.α d.Vα (Or.inr rfl) hVα δ hδα
    rcases hFw with ⟨pw, hpwF, hkpw⟩
    have hpwFδ : Mem M pw Fδ := (hFδ_mem pw).mpr ⟨hpwF, δ, w, Or.inr rfl, hkpw⟩
    have hpwV : Mem M pw d.Vα := hVα_trans Fδ pw hpwFδ hFδV
    have hwV : Mem M w d.Vα := (kpair_mem_of_trans hVα_trans hpwV hkpw).2
    obtain ⟨δ', hδ'T, hPδ⟩ := hPhi_tot δ hδV
    obtain ⟨Fδ', _, hPFδ⟩ := hPhi_tot Fδ hFδV
    obtain ⟨w', _, hPw⟩ := hPhi_tot w hwV
    obtain ⟨pw', _, hPpw⟩ := hPhi_tot pw hpwV
    have hδ'_ord : IsOrdinal M δ' := (hPhi_ord hPδ).mp (ord_mem_isOrd d.hlim.1 hδα)
    have hFδ'_is : IsCumulFn M δ' Fδ' := hPhi_cumul hPδ hPFδ hFδ_is
    have hFw' : RelApp M Fδ' δ' w' :=
      ⟨pw', (hPhi_mem hPpw hPFδ).mp hpwFδ, (hPhi_kpair hPδ hPw hPpw).mp hkpw⟩
    have ht0w' : IsSub M t0 w' := (hPhi_sub hPx0 hPw).mp hx0w
    have hδ'_not_lt : ¬ Mem M δ' d.α := by
      intro hδ'α
      obtain ⟨wr, hFwr, _⟩ := hF.2.1 δ' (Or.inl hδ'α)
      have hw_eq : w' = wr :=
        cumul_unique d.zf hδ'_ord d.hlim.1 hFδ'_is hF δ' w' wr (Or.inr rfl) (Or.inl hδ'α) hFw' hFwr
      exact ht0nV ((cumul_mem_iff hF hVα t0).mpr ⟨δ', wr, hδ'α, hFwr, hw_eq ▸ ht0w'⟩)
    have hαT : Mem M d.α T := by
      rcases ordinal_trichotomy d.zf d.hlim.1 hδ'_ord with hlt | rfl | hgt
      · exact hT_trans δ' d.α hlt hδ'T
      · exact hδ'T
      · exact False.elim (hδ'_not_lt hgt)
    -- Now α = Φ(γ) with γ ∈ α, so γ+1 ∈ α, giving Vα1 ∈ T!
    obtain ⟨γ, hγV, hPγ⟩ := hPhi_surj d.α hαT
    have hγ_ord : IsOrdinal M γ := (hPhi_ord hPγ).mpr d.hlim.1
    have hγα : Mem M γ d.α :=
      cumul_ord_mem_lt d.zf d.hlim.1 hF d.α d.Vα γ (Or.inr rfl) hVα hγ_ord hγV
    obtain ⟨γ1, hγ1_succ, hγ1α⟩ := limit_succ_mem d.zf d.hlim hγα
    obtain ⟨Fγ1, hFγ1_is, hFγ1V, _⟩ := cumul_restrict_mem d.zf d.hlim hF hVα hγ1α
    have hγ1V : Mem M γ1 d.Vα :=
      cumul_ord_sub d.zf d.hlim.1 hF d.α d.Vα (Or.inr rfl) hVα γ1 hγ1α
    obtain ⟨v1, ⟨pv1, hpv1Fγ1, hkpv1⟩, _⟩ := hFγ1_is.2.1 γ1 (Or.inr rfl)
    have hpv1V : Mem M pv1 d.Vα := hVα_trans Fγ1 pv1 hpv1Fγ1 hFγ1V
    have hv1V : Mem M v1 d.Vα := (kpair_mem_of_trans hVα_trans hpv1V hkpv1).2
    obtain ⟨γ1', _, hPγ1⟩ := hPhi_tot γ1 hγ1V
    obtain ⟨Fγ1', _, hPFγ1⟩ := hPhi_tot Fγ1 hFγ1V
    obtain ⟨v1', hv1'T, hPv1⟩ := hPhi_tot v1 hv1V
    obtain ⟨pv1', _, hPpv1⟩ := hPhi_tot pv1 hpv1V
    have hγ1'_succ : IsSucc M d.α γ1' := (hPhi_succ hPγ hPγ1).mp hγ1_succ
    have hγ1'_eq : γ1' = d.α1 :=
      zf_ext d.zf (fun z => (hγ1'_succ z).trans (d.hsucc z).symm)
    have hFγ1'_is : IsCumulFn M d.α1 Fγ1' :=
      hγ1'_eq ▸ hPhi_cumul hPγ1 hPFγ1 hFγ1_is
    have hv1'_rel : RelApp M Fγ1' d.α1 v1' :=
      ⟨pv1', (hPhi_mem hPpv1 hPFγ1).mp hpv1Fγ1,
        hγ1'_eq ▸ (hPhi_kpair hPγ1 hPv1 hPpv1).mp hkpv1⟩
    have hv1'_eq : v1' = d.Vα1 :=
      cumul_unique d.zf hα1_ord hα1_ord hFγ1'_is hF1 d.α1 v1' d.Vα1
        (Or.inr rfl) (Or.inr rfl) hv1'_rel hVα1
    have hVα1_T : Mem M d.Vα1 T := hv1'_eq ▸ hv1'T
    obtain ⟨P, hP⟩ := zf_powerset d.zf d.Vα1
    have hP_T : ∀ y : M, Mem M y P → Mem M y T :=
      fun y hy => hT_sub_closed d.Vα1 y hVα1_T ((hP y).mp hy)
    exact zf_cantor d.zf hP
      (fun y hy => hH_tot y (hP_T y hy))
      (fun y₁ y₂ x _ _ h1 h2 => hH_inj y₁ y₂ x h1 h2)

end MainDisproof

end OMA.Proof_mo_405567

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405567.main) := by
  rintro ⟨M, inst, α, α1, Vα, Vα1, j, hzf, hlim, hsucc, hVα, hVα1, hjm, hji, hjs, h2, h3⟩
  exact OMA.Proof_mo_405567.modelData_false
    ⟨hzf, α, α1, Vα, Vα1, j, hlim, hsucc, hVα, hVα1, hjm, hji, hjs, h2, h3⟩
