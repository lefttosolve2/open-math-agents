import OMAStatements.S_mo_442351

open OMA.S_mo_442351

private lemma zigzag_trans {a b c : Vertex} (h1 : ZigzagLE a b) (h2 : ZigzagLE b c) :
    ZigzagLE a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [ZigzagLE] at h1 h2 ⊢

private def Fv (v : Vertex) : Vertex := if v = 0 then 1 else v

private def Gv (_ : Vertex) : Vertex := 2

private lemma Fv_mono {a b : Vertex} (h : ZigzagLE a b) : ZigzagLE (Fv a) (Fv b) := by
  fin_cases a <;> fin_cases b <;> simp [Fv, ZigzagLE] at h ⊢

private lemma le_Fv (v : Vertex) : ZigzagLE v (Fv v) := by
  fin_cases v <;> simp [Fv, ZigzagLE]

private lemma Gv_mono {a b : Vertex} (h : ZigzagLE a b) : ZigzagLE (Gv a) (Gv b) := by
  simpa [Gv] using (show ZigzagLE (2 : Vertex) 2 from Or.inl rfl)

private lemma Gv_le_Fv (v : Vertex) : ZigzagLE (Gv v) (Fv v) := by
  fin_cases v <;> simp [Gv, Fv, ZigzagLE]

private lemma Gv_le_three (v : Vertex) : ZigzagLE (Gv v) 3 := by
  simpa [Gv] using
    (show ZigzagLE (2 : Vertex) 3 from Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))

private def mapChain (f : Vertex → Vertex)
    (hf : ∀ a b, ZigzagLE a b → ZigzagLE (f a) (f b))
    (n : ℕ) (x : Chain n) : Chain n :=
  ⟨fun i => f (x.val i), fun i j hij => hf _ _ (x.property i j hij)⟩

private def Ffun : (n : ℕ) → Chain n → Chain n :=
  fun n x => mapChain Fv (fun a b h => Fv_mono h) n x

private def Gfun : (n : ℕ) → Chain n → Chain n :=
  fun n x => mapChain Gv (fun a b h => Gv_mono h) n x

private lemma mapChain_res (f : Vertex → Vertex)
    (hf : ∀ a b, ZigzagLE a b → ZigzagLE (f a) (f b))
    {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (x : Chain n) :
    res θ (mapChain f hf n x) = mapChain f hf m (res θ x) := by
  apply Subtype.ext
  funext i
  rfl

private lemma Ffun_seq : SequenceMap Ffun := by
  intro m n θ x
  exact mapChain_res Fv (fun a b h => Fv_mono h) θ x

private lemma Gfun_seq : SequenceMap Gfun := by
  intro m n θ x
  exact mapChain_res Gv (fun a b h => Gv_mono h) θ x

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private def HidF (n : ℕ) (x : Chain n) (s : Fin (n + 1) →o Fin 2) : Chain n :=
  ⟨fun i => if s i = 0 then x.val i else Fv (x.val i), by
    intro i j hij
    have hx : ZigzagLE (x.val i) (x.val j) := x.property i j hij
    have hsi : s i = 0 ∨ s i = 1 := fin2_eq_zero_or_one (s i)
    have hsj : s j = 0 ∨ s j = 1 := fin2_eq_zero_or_one (s j)
    rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj
    · simpa [hsi, hsj] using hx
    · simpa [hsi, hsj] using zigzag_trans hx (le_Fv (x.val j))
    · have hmono : (1 : Fin 2) ≤ 0 := by
        simpa [hsi, hsj] using s.monotone hij
      simp at hmono
    · simpa [hsi, hsj] using Fv_mono hx
  ⟩

private lemma HidF_nat {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (x : Chain n) (s : Fin (n + 1) →o Fin 2) :
    res θ (HidF n x s) = HidF m (res θ x) (s.comp θ) := by
  apply Subtype.ext
  funext i
  simp [HidF, res]

private lemma HidF_zero (n : ℕ) (x : Chain n) :
    HidF n x (OrderHom.const (Fin (n + 1)) (0 : Fin 2)) = x := by
  apply Subtype.ext
  funext i
  simp [HidF]

private lemma HidF_one (n : ℕ) (x : Chain n) :
    HidF n x (OrderHom.const (Fin (n + 1)) (1 : Fin 2)) = Ffun n x := by
  apply Subtype.ext
  funext i
  simp [HidF, Ffun, mapChain]

private def HGF (n : ℕ) (x : Chain n) (s : Fin (n + 1) →o Fin 2) : Chain n :=
  ⟨fun i => if s i = 0 then Gv (x.val i) else Fv (x.val i), by
    intro i j hij
    have hx : ZigzagLE (x.val i) (x.val j) := x.property i j hij
    have hsi : s i = 0 ∨ s i = 1 := fin2_eq_zero_or_one (s i)
    have hsj : s j = 0 ∨ s j = 1 := fin2_eq_zero_or_one (s j)
    rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj
    · simpa [hsi, hsj, Gv] using Gv_mono hx
    · simpa [hsi, hsj, Gv] using Gv_le_Fv (x.val j)
    · have hmono : (1 : Fin 2) ≤ 0 := by
        simpa [hsi, hsj] using s.monotone hij
      simp at hmono
    · simpa [hsi, hsj] using Fv_mono hx
  ⟩

private lemma HGF_nat {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (x : Chain n) (s : Fin (n + 1) →o Fin 2) :
    res θ (HGF n x s) = HGF m (res θ x) (s.comp θ) := by
  apply Subtype.ext
  funext i
  simp [HGF, res]

private lemma HGF_zero (n : ℕ) (x : Chain n) :
    HGF n x (OrderHom.const (Fin (n + 1)) (0 : Fin 2)) = Gfun n x := by
  apply Subtype.ext
  funext i
  simp [HGF, Gfun, mapChain, Gv]

private lemma HGF_one (n : ℕ) (x : Chain n) :
    HGF n x (OrderHom.const (Fin (n + 1)) (1 : Fin 2)) = Ffun n x := by
  apply Subtype.ext
  funext i
  simp [HGF, Ffun, mapChain]

private def HGC (n : ℕ) (x : Chain n) (s : Fin (n + 1) →o Fin 2) : Chain n :=
  ⟨fun i => if s i = 0 then Gv (x.val i) else 3, by
    intro i j hij
    have hx : ZigzagLE (x.val i) (x.val j) := x.property i j hij
    have hsi : s i = 0 ∨ s i = 1 := fin2_eq_zero_or_one (s i)
    have hsj : s j = 0 ∨ s j = 1 := fin2_eq_zero_or_one (s j)
    rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj
    · simpa [hsi, hsj] using Gv_mono hx
    · simpa [hsi, hsj] using Gv_le_three (x.val i)
    · have hmono : (1 : Fin 2) ≤ 0 := by
        simpa [hsi, hsj] using s.monotone hij
      simp at hmono
    · simp [hsi, hsj, ZigzagLE]
  ⟩

private lemma HGC_nat {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (x : Chain n) (s : Fin (n + 1) →o Fin 2) :
    res θ (HGC n x s) = HGC m (res θ x) (s.comp θ) := by
  apply Subtype.ext
  funext i
  simp [HGC, res]

private lemma HGC_zero (n : ℕ) (x : Chain n) :
    HGC n x (OrderHom.const (Fin (n + 1)) (0 : Fin 2)) = Gfun n x := by
  apply Subtype.ext
  funext i
  simp [HGC, Gfun, mapChain, Gv]

private lemma HGC_one (n : ℕ) (x : Chain n) :
    HGC n x (OrderHom.const (Fin (n + 1)) (1 : Fin 2)) = collapse n x := by
  apply Subtype.ext
  funext i
  simp [HGC, collapse]

private lemma HidF_homotopy : HasHomotopy (fun _ x => x) Ffun := by
  refine ⟨fun n x s => HidF n x s, ?_, ?_, ?_⟩
  · intro m n θ x s
    exact HidF_nat θ x s
  · intro n x
    exact HidF_zero n x
  · intro n x
    exact HidF_one n x

private lemma HGF_homotopy : HasHomotopy Gfun Ffun := by
  refine ⟨fun n x s => HGF n x s, ?_, ?_, ?_⟩
  · intro m n θ x s
    exact HGF_nat θ x s
  · intro n x
    exact HGF_zero n x
  · intro n x
    exact HGF_one n x

private lemma HGC_homotopy : HasHomotopy Gfun collapse := by
  refine ⟨fun n x s => HGC n x s, ?_, ?_, ?_⟩
  · intro m n θ x s
    exact HGC_nat θ x s
  · intro n x
    exact HGC_zero n x
  · intro n x
    exact HGC_one n x

private def singletonChain (v : Vertex) : Chain 0 :=
  ⟨fun _ => v, by intro i j hij; exact Or.inl rfl⟩

private def tailFirst (S : (n : ℕ) → Chain n → Chain (n + 1)) (v : Vertex) : Vertex :=
  (S 0 (singletonChain v)).val 0

private lemma chain0_eq_of_val {x y : Chain 0} (h : x.val 0 = y.val 0) : x = y := by
  apply Subtype.ext
  funext i
  fin_cases i
  simpa using h

private lemma first_coord_S
    (S : (n : ℕ) → Chain n → Chain (n + 1))
    (hnat : ∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (x : Chain n),
      res (lift θ) (S n x) = S m (res θ x))
    {n : ℕ} (x : Chain n) (j : Fin (n + 1)) :
    (S n x).val 0 = tailFirst S (x.val j) := by
  let θ : Fin (0 + 1) →o Fin (n + 1) := OrderHom.const (Fin (0 + 1)) j
  have h := hnat 0 n θ x
  have hres : res θ x = singletonChain (x.val j) := by
    apply chain0_eq_of_val
    simp [res, θ, singletonChain]
  have h0 : (S n x).val 0 = (S 0 (res θ x)).val 0 := by
    have hh := congrArg (fun y : Chain 1 => y.val 0) h
    simp only [res, Function.comp_apply] at hh
    rw [show lift θ (0 : Fin 2) = 0 from rfl] at hh
    exact hh
  have h0' : (S n x).val 0 = (S 0 (singletonChain (x.val j))).val 0 := by
    rw [h0, hres]
  simpa [tailFirst] using h0'

private def pairChain (a b : Vertex) (h : ZigzagLE a b) : Chain 1 :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [h, ZigzagLE] at hij ⊢
  ⟩

private lemma a_eq_pair
    (S : (n : ℕ) → Chain n → Chain (n + 1))
    (hnat : ∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (x : Chain n),
      res (lift θ) (S n x) = S m (res θ x))
    {a b : Vertex} (h : ZigzagLE a b) :
    tailFirst S a = tailFirst S b := by
  let x : Chain 1 := pairChain a b h
  have h0 := first_coord_S S hnat x (0 : Fin 2)
  have h1 := first_coord_S S hnat x (1 : Fin 2)
  have h0' : tailFirst S a = (S 1 x).val 0 := by
    simpa [x, pairChain] using h0.symm
  have h1' : (S 1 x).val 0 = tailFirst S b := by
    simpa [x, pairChain] using h1
  exact h0'.trans h1'

private lemma a_le
    (S : (n : ℕ) → Chain n → Chain (n + 1))
    (htail : ∀ (n : ℕ) (x : Chain n), tail (S n x) = x)
    (v : Vertex) :
    ZigzagLE (tailFirst S v) v := by
  let x : Chain 0 := singletonChain v
  have hchain := (S 0 x).property (0 : Fin 2) (1 : Fin 2) (by decide)
  have htailv := congrArg (fun y : Chain 0 => y.val 0) (htail 0 x)
  have h2 : (S 0 x).val 1 = v := by
    simpa [tail, x, singletonChain] using htailv
  have h1 : (S 0 x).val 0 = tailFirst S v := by simp [tailFirst, x]
  simpa [h1, h2] using hchain

private lemma zigzag_to_zero {c : Vertex} (h : ZigzagLE c 0) : c = 0 := by
  fin_cases c <;> simp [ZigzagLE] at h ⊢

private lemma zigzag_to_two {c : Vertex} (h : ZigzagLE c 2) : c = 2 := by
  fin_cases c <;> simp [ZigzagLE] at h ⊢

private lemma not_hasTailSection : ¬ HasTailSection := by
  rintro ⟨S, htail, hnat⟩
  have h01 : tailFirst S 0 = tailFirst S 1 := by
    apply a_eq_pair S hnat
    simp [ZigzagLE]
  have h21 : tailFirst S 2 = tailFirst S 1 := by
    apply a_eq_pair S hnat
    simp [ZigzagLE]
  have h23 : tailFirst S 2 = tailFirst S 3 := by
    apply a_eq_pair S hnat
    simp [ZigzagLE]
  have h02 : tailFirst S 0 = tailFirst S 2 := h01.trans h21.symm
  have hle0 : ZigzagLE (tailFirst S 0) 0 := a_le S htail 0
  have hle2 : ZigzagLE (tailFirst S 2) 2 := a_le S htail 2
  have hle02 : ZigzagLE (tailFirst S 0) 2 := by
    simpa [h02] using hle2
  have hc0 : tailFirst S 0 = 0 := zigzag_to_zero hle0
  have hc2 : tailFirst S 0 = 2 := zigzag_to_two hle02
  exact (by decide : (0 : Vertex) ≠ 2) (hc0.symm.trans hc2)

theorem OMA.solution : type_of% @OMA.S_mo_442351.main := by
  constructor
  · refine ⟨Ffun, Gfun, Ffun_seq, Gfun_seq, ?_, ?_, ?_⟩
    · exact HidF_homotopy
    · exact HGF_homotopy
    · exact HGC_homotopy
  · exact not_hasTailSection
