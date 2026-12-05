import OMAStatements.S_mo_371362

namespace OMA.S_mo_371362.Aux
open OMA.S_mo_371362 Encodable

noncomputable def mach (p : List Bool → Bool) (o : List Bool) : TM := ⟨fun q a =>
  if q % 3 = 0 then
    match decode (α := List Bool) (q / 3) with
    | none => none
    | some l => match a with
      | Sym.blank => if p l.reverse then
          (match o.reverse with
           | [] => none
           | b :: r => some (3 * encode r + 1, symOf b, Dir.L)) else none
      | s => some (3 * encode (symBit s :: l), s, Dir.R)
  else if q % 3 = 1 then
    match decode (α := List Bool) (q / 3) with
    | none => none
    | some [] => some (2, a, Dir.R)
    | some (b :: r) => some (3 * encode r + 1, symOf b, Dir.L)
  else none⟩

theorem stepL (M : TM) (c : Cfg) (q s) (h : M.trans c.st c.head = some (q, s, Dir.L)) :
    step M c = ⟨q, c.left.tail, c.left.headD Sym.blank, s :: c.right⟩ := by
  unfold step; rw [h]; rcases c with ⟨st, l, hd, r⟩; cases l <;> rfl

theorem stepR (M : TM) (c : Cfg) (q s) (h : M.trans c.st c.head = some (q, s, Dir.R)) :
    step M c = ⟨q, s :: c.left, c.right.headD Sym.blank, c.right.tail⟩ := by
  unfold step; rw [h]; rcases c with ⟨st, l, hd, r⟩; cases r <;> rfl

theorem run_add (M : TM) (m n : ℕ) (c : Cfg) : run M (m + n) c = run M n (run M m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.add_right_comm]; simp only [run]; exact ih _

theorem run_halted (M : TM) (n : ℕ) (c : Cfg) (h : halted M c) : run M n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : step M c = c := by unfold step; unfold halted at h; rw [h]
    simp only [run, this, ih]

theorem halted_mono (M : TM) (t T : ℕ) (c : Cfg) (hle : t ≤ T) (h : halted M (run M t c)) :
    halted M (run M T c) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run_add, run_halted _ _ _ h]; exact h

theorem read_phase (p o) (rest : List Sym) : ∀ (x l : List Bool) (L : List Sym) (h : Sym) (R : List Sym),
    (h :: R = symsOf x ++ Sym.blank :: rest ∨ h :: R ++ [Sym.blank] = symsOf x ++ Sym.blank :: rest) →
    ∃ R0, (R0 = rest ∨ R0 ++ [Sym.blank] = rest) ∧
      run (mach p o) x.length ⟨3 * encode l, L, h, R⟩ =
        ⟨3 * encode (x.reverse ++ l), (symsOf x).reverse ++ L, Sym.blank, R0⟩ := by
  intro x
  induction x with
  | nil =>
    intro l L h R hr
    simp [symsOf] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, hR⟩
    · exact ⟨_, Or.inl rfl, by simp [run, symsOf]⟩
    · exact ⟨R, Or.inr hR, by simp [run, symsOf]⟩
  | cons b x ih =>
    intro l L h R hr
    have hs : step (mach p o) ⟨3 * encode l, L, h, R⟩ =
        ⟨3 * encode (b :: l), symOf b :: L, R.headD Sym.blank, R.tail⟩ := by
      have hh : h = symOf b := by
        rcases hr with hr | hr <;> simp [symsOf] at hr <;> exact hr.1
      subst hh
      apply stepR
      have h1 : 3 * encode l % 3 = 0 := by omega
      have h2 : 3 * encode l / 3 = encode l := by omega
      simp only [mach, h1, h2, encodek, if_true]
      cases b <;> rfl
    simp only [List.length_cons, run, hs]
    have := ih (b :: l) (symOf b :: L) (R.headD Sym.blank) R.tail ?_
    · obtain ⟨R0, h0, he⟩ := this
      refine ⟨R0, h0, ?_⟩
      rw [he]; simp [symsOf]
    · rcases hr with hr | hr
      · simp [symsOf] at hr
        obtain ⟨-, rfl⟩ := hr
        left
        cases hx : x <;> simp [symsOf]
      · simp [symsOf] at hr
        obtain ⟨-, hr⟩ := hr
        cases R with
        | nil => left; simpa [symsOf] using hr
        | cons a r => right; simpa [symsOf] using hr


theorem write_phase (p o) : ∀ (r : List Bool) (L : List Sym) (h : Sym) (R : List Sym),
    ∃ L' h', run (mach p o) r.length ⟨3 * encode r + 1, L, h, R⟩ =
      ⟨1, L', h', (symsOf r).reverse ++ R⟩ := by
  intro r
  induction r with
  | nil => intro L h R; exact ⟨L, h, by simp [run, symsOf, encode_list_nil]⟩
  | cons b r ih =>
    intro L h R
    have hs : step (mach p o) ⟨3 * encode (b :: r) + 1, L, h, R⟩ =
        ⟨3 * encode r + 1, L.tail, L.headD Sym.blank, symOf b :: R⟩ := by
      apply stepL
      have h1 : (3 * encode (b :: r) + 1) % 3 = 1 := by omega
      have h2 : (3 * encode (b :: r) + 1) / 3 = encode (b :: r) := by omega
      simp only [mach, h1, h2, encodek]
      rfl
    obtain ⟨L', h', he⟩ := ih L.tail (L.headD Sym.blank) (symOf b :: R)
    refine ⟨L', h', ?_⟩
    simp only [List.length_cons, run, hs, he]
    simp [symsOf]

theorem run_false (p o) (x : List Bool) (rest : List Sym) (L : List Sym) (h : Sym) (R : List Sym)
    (hr : h :: R = symsOf x ++ Sym.blank :: rest ∨ h :: R ++ [Sym.blank] = symsOf x ++ Sym.blank :: rest)
    (hp : p x = false) :
    halted (mach p o) (run (mach p o) x.length ⟨0, L, h, R⟩) ∧
      outBits (run (mach p o) x.length ⟨0, L, h, R⟩) = [] := by
  obtain ⟨R0, -, he⟩ := read_phase p o rest x [] L h R hr
  have e0 : (3 * encode ([] : List Bool)) = 0 := by simp [encode_list_nil]
  rw [e0] at he
  rw [he]
  refine ⟨?_, by simp [outBits, nonBlank, bitsOf]⟩
  have h1 : 3 * encode (x.reverse ++ []) % 3 = 0 := by omega
  have h2 : 3 * encode (x.reverse ++ []) / 3 = encode (x.reverse ++ []) := by omega
  simp only [halted, mach, h1, h2, encodek, if_true]
  simp [hp]

theorem run_true (p o) (b : Bool) (r1 : List Bool) (ho : o.reverse = b :: r1)
    (x : List Bool) (rest : List Sym) (L : List Sym) (h : Sym) (R : List Sym)
    (hr : h :: R = symsOf x ++ Sym.blank :: rest ∨ h :: R ++ [Sym.blank] = symsOf x ++ Sym.blank :: rest)
    (hp : p x = true) :
    ∃ R0, (R0 = rest ∨ R0 ++ [Sym.blank] = rest) ∧
    halted (mach p o) (run (mach p o) (x.length + 1 + r1.length + 1) ⟨0, L, h, R⟩) ∧
      outBits (run (mach p o) (x.length + 1 + r1.length + 1) ⟨0, L, h, R⟩) =
        bitsOf ((symsOf o ++ R0).takeWhile nonBlank) := by
  obtain ⟨R0, h0, he⟩ := read_phase p o rest x [] L h R hr
  have e0 : (3 * encode ([] : List Bool)) = 0 := by simp [encode_list_nil]
  rw [e0] at he
  refine ⟨R0, h0, ?_⟩
  have hs1 : step (mach p o) ⟨3 * encode (x.reverse ++ []), (symsOf x).reverse ++ L, Sym.blank, R0⟩ =
      ⟨3 * encode r1 + 1, ((symsOf x).reverse ++ L).tail, ((symsOf x).reverse ++ L).headD Sym.blank,
        symOf b :: R0⟩ := by
    apply stepL
    have h1 : 3 * encode (x.reverse ++ []) % 3 = 0 := by omega
    have h2 : 3 * encode (x.reverse ++ []) / 3 = encode (x.reverse ++ []) := by omega
    simp only [mach, h1, h2, encodek, if_true]
    simp [hp, ho]
  obtain ⟨L', h', hw⟩ := write_phase p o r1 ((symsOf x).reverse ++ L).tail
    (((symsOf x).reverse ++ L).headD Sym.blank) (symOf b :: R0)
  have hs2 : step (mach p o) ⟨1, L', h', (symsOf r1).reverse ++ symOf b :: R0⟩ =
      ⟨2, h' :: L', ((symsOf r1).reverse ++ symOf b :: R0).headD Sym.blank,
        ((symsOf r1).reverse ++ symOf b :: R0).tail⟩ := by
    apply stepR
    have h1 : (1 : ℕ) % 3 = 1 := by omega
    have h2 : (1 : ℕ) / 3 = encode ([] : List Bool) := by simp [encode_list_nil]
    simp only [mach, h1, h2, encodek]
    rfl
  have hrun : run (mach p o) (x.length + 1 + r1.length + 1) ⟨0, L, h, R⟩ =
      ⟨2, h' :: L', ((symsOf r1).reverse ++ symOf b :: R0).headD Sym.blank,
        ((symsOf r1).reverse ++ symOf b :: R0).tail⟩ := by
    rw [run_add, run_add, run_add, he]
    simp only [run, hs1, hw, hs2]
  have ho' : o = (b :: r1).reverse := by rw [← ho, List.reverse_reverse]
  have hl : (symsOf r1).reverse ++ symOf b :: R0 = symsOf o ++ R0 := by
    subst ho'; simp [symsOf]
  rw [hrun, hl]
  refine ⟨?_, ?_⟩
  · simp only [halted, mach]; rfl
  · have hne : symsOf o ++ R0 ≠ [] := by subst ho'; simp [symsOf]
    simp only [outBits]
    congr 2
    cases hh : symsOf o ++ R0 with
    | nil => exact absurd hh hne
    | cons a t => rfl


theorem init_eq (T : List Sym) : ∃ h R, initCfg T = ⟨0, [], h, R⟩ ∧
    (h :: R = T ∨ (T = [] ∧ h = Sym.blank ∧ R = [])) := by
  cases T with
  | nil => exact ⟨_, _, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
  | cons a t => exact ⟨_, _, rfl, Or.inl rfl⟩

theorem run_eq_of_halted (M : TM) (t T : ℕ) (c : Cfg) (hle : t ≤ T) (h : halted M (run M t c)) :
    run M T c = run M t c := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run_add, run_halted _ _ _ h]

theorem sigma2 (K : Set (List Bool)) : InSigma2P K := by
  classical
  let p : List Bool → Bool := fun x => decide (x ∈ K)
  have ho : ([true] : List Bool).reverse = true :: [] := rfl
  -- general facts on tripleTape
  have key : ∀ x y z : List Bool,
      (halted (mach p [true]) (run (mach p [true]) (x.length + 2) (initCfg (tripleTape x y z)))) ∧
      (y = [] → z = [] → (accepts (run (mach p [true]) (x.length + 2) (initCfg (tripleTape x y z))) ↔ x ∈ K)) := by
    intro x y z
    obtain ⟨h, R, hi, hT⟩ := init_eq (tripleTape x y z)
    have hr : h :: R = symsOf x ++ Sym.blank :: (symsOf y ++ Sym.blank :: symsOf z) ∨
        h :: R ++ [Sym.blank] = symsOf x ++ Sym.blank :: (symsOf y ++ Sym.blank :: symsOf z) := by
      left
      rcases hT with hT | ⟨hT, -, -⟩
      · rw [hT]; simp [tripleTape]
      · simp [tripleTape] at hT
    rw [hi]
    by_cases hx : x ∈ K
    · have hp : p x = true := by simp [p, hx]
      obtain ⟨R0, h0, hh, hout⟩ := run_true p [true] true [] ho x _ [] h R hr hp
      refine ⟨by simpa using hh, ?_⟩
      intro hy hz
      subst hy hz
      have : (x.length + 1 + ([] : List Bool).length + 1) = x.length + 2 := by simp
      rw [this] at hout
      simp only [accepts, hout, hx, iff_true]
      simp [symsOf] at h0
      rcases h0 with rfl | h0
      · rfl
      · have : R0 = [] := by
          cases R0 with
          | nil => rfl
          | cons a t => simp at h0
        subst this
        rfl
    · have hp : p x = false := by simp [p, hx]
      obtain ⟨hh, hout⟩ := run_false p [true] x _ [] h R hr hp
      refine ⟨halted_mono _ _ _ _ (by omega) hh, ?_⟩
      intro _ _
      rw [run_eq_of_halted _ _ _ _ (by omega) hh]
      simp [accepts, hout, hx]
  refine ⟨2, 1, 0, 0, 0, 0, mach p [true], ?_, ?_⟩
  · intro x y z
    exact halted_mono _ _ _ _ (by simp; omega) (key x y z).1
  · intro x
    simp only [zero_mul, zero_add, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · intro hx
      refine ⟨[], rfl, ?_⟩
      intro z hz
      subst hz
      rw [run_eq_of_halted _ _ _ _ (by simp; omega) (key x [] []).1]
      exact ((key x [] []).2 rfl rfl).2 hx
    · rintro ⟨y, rfl, hz⟩
      have := hz [] rfl
      rw [run_eq_of_halted _ _ _ _ (by simp; omega) (key x [] []).1] at this
      exact ((key x [] []).2 rfl rfl).1 this

def Yo : List Bool := [false, false, true, false, false, true]

theorem Yo_mem : Yo ∈ formulaIsoLang := by
  refine ⟨Formula.fvar 0, Formula.fvar 0, ?_, ?_⟩
  · simp [encIsoInst, encFormula, encNat, natBits, Yo]
  · refine ⟨Equiv.refl _, ?_⟩
    intro x
    simp [Formula.eval, permAssign, isoVars, Formula.occ]
    rfl

theorem nil_not_mem : ([] : List Bool) ∉ formulaIsoLang := by
  rintro ⟨F1, F2, h, -⟩
  cases F1 <;> simp [encIsoInst, encFormula] at h

theorem nphard : NPHard formulaIsoLang := by
  classical
  intro L _
  let p : List Bool → Bool := fun x => decide (x ∈ L)
  have ho : Yo.reverse = true :: [false, false, true, false, false] := rfl
  have key : ∀ x : List Bool,
      halted (mach p Yo) (run (mach p Yo) (x.length + 7) (initCfg (symsOf x))) ∧
      (x ∈ L ↔ outBits (run (mach p Yo) (x.length + 7) (initCfg (symsOf x))) ∈ formulaIsoLang) := by
    intro x
    obtain ⟨h, R, hi, hT⟩ := init_eq (symsOf x)
    have hr : h :: R = symsOf x ++ Sym.blank :: [] ∨
        h :: R ++ [Sym.blank] = symsOf x ++ Sym.blank :: [] := by
      rcases hT with hT | ⟨hT, rfl, rfl⟩
      · right; rw [hT]
      · left; rw [hT]; rfl
    rw [hi]
    by_cases hx : x ∈ L
    · have hp : p x = true := by simp [p, hx]
      obtain ⟨R0, h0, hh, hout⟩ := run_true p Yo true _ ho x [] [] h R hr hp
      have h7 : x.length + 1 + [false, false, true, false, false].length + 1 = x.length + 7 := by simp
      rw [h7] at hh hout
      refine ⟨hh, ?_⟩
      simp only [hx, true_iff, hout]
      have : R0 = [] := by
        rcases h0 with h0 | h0
        · exact h0
        · cases R0 <;> simp at h0
      subst this
      have : bitsOf ((symsOf Yo ++ []).takeWhile nonBlank) = Yo := by
        rfl
      rw [this]; exact Yo_mem
    · have hp : p x = false := by simp [p, hx]
      obtain ⟨hh, hout⟩ := run_false p Yo x [] [] h R hr hp
      refine ⟨halted_mono _ _ _ _ (by omega) hh, ?_⟩
      rw [run_eq_of_halted _ _ _ _ (by omega) hh, hout]
      simp only [hx, false_iff]
      exact nil_not_mem
  refine ⟨7, 1, mach p Yo, ?_, ?_⟩
  · intro x
    exact halted_mono _ _ _ _ (by simp; omega) (key x).1
  · intro x
    rw [run_eq_of_halted _ _ _ _ (by simp; omega) (key x).1]
    exact (key x).2

end OMA.S_mo_371362.Aux

theorem OMA.solution : type_of% @OMA.S_mo_371362.main :=
  ⟨OMA.S_mo_371362.Aux.sigma2 _, OMA.S_mo_371362.Aux.nphard⟩
