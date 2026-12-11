import OMAStatements.S_mo_496911

namespace OMA.P_mo_496911

open OMA.S_mo_496911

/-! ### Part 1: Basic `BoxMorph` lemmas and category laws -/

private theorem boxMorph_ext {k m n : Nat} {f g : BoxMorph k m n}
    (hfn : f.fn = g.fn) (hlab : f.lab = g.lab) : f = g := by
  cases f; cases g
  simp only at hfn hlab
  subst hfn; subst hlab; rfl

private theorem boxComp_lab_of_eq {k m n p : Nat} (g : BoxMorph k n p) (f : BoxMorph k m n)
    {y : Fin n} {z : Fin p} (hy : g.fn y = z) :
    (boxComp g f).lab z = f.lab y := by
  dsimp only [boxComp]
  cases h : findPreimage g.fn z with
  | inl q =>
    rcases q with ⟨y', hy'⟩
    have : y' = y := g.inj (hy'.trans hy.symm)
    dsimp only; rw [this]
  | inr hnone => exact absurd hy (hnone y)

private theorem boxComp_lab_of_ne {k m n p : Nat} (g : BoxMorph k n p) (f : BoxMorph k m n)
    {z : Fin p} (hne : ∀ y : Fin n, g.fn y ≠ z) :
    (boxComp g f).lab z = g.lab z := by
  dsimp only [boxComp]
  cases h : findPreimage g.fn z with
  | inl q => exact absurd q.2 (hne q.1)
  | inr _ => rfl

private theorem boxComp_id_left (k m n : Nat) (f : BoxMorph k m n) :
    boxComp (boxId k n) f = f := by
  apply boxMorph_ext
  · rfl
  · funext z
    exact boxComp_lab_of_eq (boxId k n) f (y := z) rfl

private theorem boxComp_id_right (k m n : Nat) (f : BoxMorph k m n) :
    boxComp f (boxId k m) = f := by
  apply boxMorph_ext
  · rfl
  · funext z
    cases h : findPreimage f.fn z with
    | inl q =>
      rw [boxComp_lab_of_eq f (boxId k m) q.2]
      exact ((f.lab_spec z).mp ⟨q.1, q.2⟩).symm
    | inr hnone =>
      exact boxComp_lab_of_ne f (boxId k m) hnone

private theorem boxComp_assoc (k m n p q : Nat)
    (h : BoxMorph k p q) (g : BoxMorph k n p) (f : BoxMorph k m n) :
    boxComp h (boxComp g f) = boxComp (boxComp h g) f := by
  apply boxMorph_ext
  · rfl
  · funext w
    cases hh : findPreimage h.fn w with
    | inl pz =>
      rcases pz with ⟨z, hz⟩
      rw [boxComp_lab_of_eq h (boxComp g f) hz]
      cases hg : findPreimage g.fn z with
      | inl py =>
        rcases py with ⟨y, hy⟩
        rw [boxComp_lab_of_eq g f hy]
        have hcomp : (boxComp h g).fn y = w := by dsimp [boxComp]; rw [hy, hz]
        rw [boxComp_lab_of_eq (boxComp h g) f hcomp]
      | inr hnone_g =>
        rw [boxComp_lab_of_ne g f hnone_g]
        have hnone_hg : ∀ y : Fin n, (boxComp h g).fn y ≠ w := by
          intro y hy
          exact hnone_g y (h.inj (hy.trans hz.symm))
        rw [boxComp_lab_of_ne (boxComp h g) f hnone_hg, boxComp_lab_of_eq h g hz]
    | inr hnone_h =>
      rw [boxComp_lab_of_ne h (boxComp g f) hnone_h]
      have hnone_hg : ∀ y : Fin n, (boxComp h g).fn y ≠ w := by
        intro y hy
        exact hnone_h (g.fn y) hy
      rw [boxComp_lab_of_ne (boxComp h g) f hnone_hg, boxComp_lab_of_ne h g hnone_h]

/-! ### Part 2: Finite permutations, `k = 0` (`∐_n B S_n`), and `k = 1` -/

/-- Swap two indices `a b : Fin n`. -/
private def finSwap {n : Nat} (a b : Fin n) : Equiv.Perm (Fin n) where
  toFun i := if i = a then b else if i = b then a else i
  invFun i := if i = a then b else if i = b then a else i
  left_inv i := by
    by_cases h1 : i = a
    · rw [h1]; by_cases h2 : b = a <;> simp [h2]
    · by_cases h2 : i = b
      · rw [h2]; simp
      · simp [h1, h2]
  right_inv i := by
    by_cases h1 : i = a
    · rw [h1]; by_cases h2 : b = a <;> simp [h2]
    · by_cases h2 : i = b
      · rw [h2]; simp
      · simp [h1, h2]

private theorem finSwap_self {n : Nat} (a b : Fin n) : finSwap a b a = b := by
  simp [finSwap]

private theorem finSwap_other {n : Nat} (a b : Fin n) : finSwap a b b = a := by
  by_cases h : b = a <;> simp [finSwap, h]

private theorem fin_inj_le {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le n
  | succ m' ih =>
    cases n with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m'⟩)
    | succ n' =>
      let lastM : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
      let lastN : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
      let g : Fin (m' + 1) → Fin (n' + 1) := fun i => finSwap (f lastM) lastN (f i)
      have hg_inj : Function.Injective g := (finSwap (f lastM) lastN).injective.comp hf
      have hg_last : g lastM = lastN := finSwap_self (f lastM) lastN
      let g' : Fin m' → Fin n' := fun i =>
        let y := g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have hne : y ≠ lastN := by
          intro heq
          have := hg_inj (heq.trans hg_last.symm)
          have hval : i.val = m' := congrArg Fin.val this
          exact Nat.ne_of_lt i.isLt hval
        ⟨y.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt) (fun hv => hne (Fin.ext hv))⟩
      have hg'_inj : Function.Injective g' := by
        intro i j hij
        have hval : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
            (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := congrArg (Fin.val : Fin n' → Nat) hij
        have hfin : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
            g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hval
        exact Fin.ext (congrArg (Fin.val : Fin (m' + 1) → Nat) (hg_inj hfin))
      exact Nat.succ_le_succ (ih g' hg'_inj)

private theorem fin_inj_surj {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  induction n with
  | zero => intro y; exact Fin.elim0 y
  | succ m ih =>
    intro y
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let s := finSwap (f last) last
    let g : Fin (m + 1) → Fin (m + 1) := fun i => s (f i)
    have hg_inj : Function.Injective g := s.injective.comp hf
    have hg_last : g last = last := finSwap_self (f last) last
    let g' : Fin m → Fin m := fun i =>
      let w := g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne : w ≠ last := by
        intro heq
        have := hg_inj (heq.trans hg_last.symm)
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val this)
      ⟨w.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt) (fun hv => hne (Fin.ext hv))⟩
    have hg'_inj : Function.Injective g' := by
      intro i j hij
      have hval : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
          (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := congrArg (Fin.val : Fin m → Nat) hij
      exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) (hg_inj (Fin.ext hval)))
    by_cases hsy : s y = last
    · refine ⟨last, ?_⟩
      have h1 : s (f last) = s y := hg_last.trans hsy.symm
      exact s.injective h1
    · have hlt : (s y).val < m :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (s y).isLt) (fun hv => hsy (Fin.ext hv))
      rcases ih g' hg'_inj ⟨(s y).val, hlt⟩ with ⟨i, hi⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
      have hval : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = (s y).val := congrArg (Fin.val : Fin m → Nat) hi
      exact s.injective (Fin.ext hval)

private def equivOfInj {n : Nat} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) where
  toFun := f
  invFun y :=
    match findPreimage f y with
    | PSum.inl ⟨x, _⟩ => x
    | PSum.inr hnone =>
      have hcontra : False := by
        rcases fin_inj_surj f hf y with ⟨x, hx⟩
        exact hnone x hx
      False.elim hcontra
  left_inv x := by
    dsimp only
    cases h : findPreimage f (f x) with
    | inl q => exact hf q.2
    | inr hnone => exact absurd rfl (hnone x)
  right_inv y := by
    dsimp only
    cases h : findPreimage f y with
    | inl q => exact q.2
    | inr hnone =>
      exfalso
      rcases fin_inj_surj f hf y with ⟨x, hx⟩
      exact hnone x hx

private theorem box0_eq_dim (m n : Nat) (h : Nonempty (BoxMorph 0 m n)) : m = n := by
  rcases h with ⟨f⟩
  have hle1 : m ≤ n := fin_inj_le f.fn f.inj
  have hsurj : ∀ y : Fin n, ∃ x : Fin m, f.fn x = y := by
    intro y
    apply (f.lab_spec y).mpr
    cases hl : f.lab y with
    | none => rfl
    | some c => exact Fin.elim0 c
  let inv : Fin n → Fin m := fun y =>
    match findPreimage f.fn y with
    | PSum.inl ⟨x, _⟩ => x
    | PSum.inr hnone =>
      have hcontra : False := by
        rcases hsurj y with ⟨x, hx⟩
        exact hnone x hx
      False.elim hcontra
  have hinv_inj : Function.Injective inv := by
    intro y₁ y₂ heq
    have h1 : f.fn (inv y₁) = y₁ := by
      dsimp only [inv]
      cases h : findPreimage f.fn y₁ with
      | inl q => exact q.2
      | inr hnone =>
        exfalso; rcases hsurj y₁ with ⟨x, hx⟩; exact hnone x hx
    have h2 : f.fn (inv y₂) = y₂ := by
      dsimp only [inv]
      cases h : findPreimage f.fn y₂ with
      | inl q => exact q.2
      | inr hnone =>
        exfalso; rcases hsurj y₂ with ⟨x, hx⟩; exact hnone x hx
    rw [← h1, ← h2, heq]
  have hle2 : n ≤ m := fin_inj_le inv hinv_inj
  exact Nat.le_antisymm hle1 hle2

private def permMorph (k : Nat) {n : Nat} (e : Equiv.Perm (Fin n)) : BoxMorph k n n where
  fn := e
  inj := e.injective
  lab := fun _ => none
  lab_spec := fun y => ⟨fun _ => rfl, fun _ => ⟨e.symm y, e.apply_symm_apply y⟩⟩

private theorem box0_equiv_perm (n : Nat) :
    ∃ e : BoxMorph 0 n n ≃ Equiv.Perm (Fin n),
      e (boxId 0 n) = Equiv.refl (Fin n) ∧
      ∀ f g : BoxMorph 0 n n, e (boxComp g f) = (e f).trans (e g) := by
  let e : BoxMorph 0 n n ≃ Equiv.Perm (Fin n) :=
    { toFun := fun f => equivOfInj f.fn f.inj
      invFun := fun p => permMorph 0 p
      left_inv := fun f => by
        apply boxMorph_ext
        · rfl
        · funext y
          cases hl : f.lab y with
          | none => rfl
          | some c => exact Fin.elim0 c
      right_inv := fun p => by
        apply Equiv.ext
        intro x; rfl }
  refine ⟨e, ?_, ?_⟩
  · apply Equiv.ext; intro x; rfl
  · intro f g
    apply Equiv.ext; intro x; rfl

private theorem box1_initial (n : Nat) :
    ∃ f : BoxMorph 1 0 n, ∀ g : BoxMorph 1 0 n, g = f := by
  refine ⟨allZeroMorph 1 (by decide) n, ?_⟩
  intro g
  apply boxMorph_ext
  · funext x; exact Fin.elim0 x
  · funext y
    cases hl : g.lab y with
    | none =>
      rcases (g.lab_spec y).mpr hl with ⟨x, _⟩
      exact Fin.elim0 x
    | some c =>
      have hc : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
      rw [hc]; rfl

/-! ### Part 3: Commuting `Fin`-indexed products and `π₁(N(□_k), 0) ≅ ℤ^{k-1}` -/

private def foldFin {G : Type} [Group G] : (n : Nat) → (Fin n → G) → G
  | 0, _ => 1
  | m + 1, v => foldFin m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * v ⟨m, Nat.lt_succ_self m⟩

private theorem foldFin_one {G : Type} [Group G] (n : Nat) :
    foldFin n (fun _ : Fin n => (1 : G)) = 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [foldFin, ih]

private theorem foldFin_congr {G : Type} [Group G] {n : Nat} {u v : Fin n → G}
    (h : ∀ i, u i = v i) : foldFin n u = foldFin n v := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem foldFin_comm_left {G : Type} [Group G] {n : Nat} {a : G} {v : Fin n → G}
    (hcomm : ∀ i, a * v i = v i * a) :
    a * foldFin n v = foldFin n v * a := by
  induction n with
  | zero => simp [foldFin]
  | succ m ih =>
    simp only [foldFin]
    rw [← mul_assoc, ih (fun i => hcomm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      mul_assoc, hcomm ⟨m, Nat.lt_succ_self m⟩, ← mul_assoc]

private theorem foldFin_mul_at {G : Type} [Group G] {n : Nat} (z₀ : Fin n) (a : G) (v : Fin n → G)
    (hcomm : ∀ i, a * v i = v i * a) :
    foldFin n (fun i => if i = z₀ then a * v i else v i) = a * foldFin n v := by
  induction n with
  | zero => exact Fin.elim0 z₀
  | succ m ih =>
    simp only [foldFin]
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    by_cases hz : z₀ = last
    · subst hz
      have hleft : foldFin m (fun i : Fin m =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = last then
              a * v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          foldFin m (fun i : Fin m => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply foldFin_congr; intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ last :=
          fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [hne]
      rw [hleft, if_pos rfl, ← mul_assoc,
        ← foldFin_comm_left (fun i => hcomm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), mul_assoc]
    · have hlt : z₀.val < m :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z₀.isLt) (fun hv => hz (Fin.ext hv))
      let z₀' : Fin m := ⟨z₀.val, hlt⟩
      have hleft : foldFin m (fun i : Fin m =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = z₀ then
              a * v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          foldFin m (fun i : Fin m =>
            if i = z₀' then a * v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply foldFin_congr; intro i
        by_cases hi : i = z₀'
        · have heq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = z₀ :=
            Fin.ext (congrArg (Fin.val : Fin m → Nat) hi)
          rw [if_pos heq, if_pos hi]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ z₀ :=
            fun h => hi (Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) h))
          rw [if_neg hne, if_neg hi]
      have hne_last : last ≠ z₀ := fun h => hz h.symm
      rw [hleft, if_neg hne_last,
        ih z₀' (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hcomm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        mul_assoc]

private def preimageChoose {n p : Nat} {α : Type}
    (u : Fin n → Fin p) (ψ : Fin n → α) (φ : Fin p → α) (z : Fin p) : α :=
  match findPreimage u z with
  | PSum.inl ⟨y, _⟩ => ψ y
  | PSum.inr _ => φ z

private theorem foldFin_split_inj {G : Type} [Group G] {n p : Nat}
    (u : Fin n → Fin p) (hu : Function.Injective u)
    (ψ : Fin n → G) (φ : Fin p → G)
    (hcomm : ∀ (i : Fin n) (j : Fin p), ψ i * φ j = φ j * ψ i)
    (hcommψ : ∀ (i j : Fin n), ψ i * ψ j = ψ j * ψ i) :
    foldFin p (preimageChoose u ψ φ) =
    foldFin p (preimageChoose u (fun _ => (1 : G)) φ) * foldFin n ψ := by
  induction n generalizing φ with
  | zero =>
    simp only [foldFin, mul_one]
    apply foldFin_congr; intro z
    dsimp only [preimageChoose]
    cases h : findPreimage u z with
    | inl q => exact Fin.elim0 q.1
    | inr _ => rfl
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let u' : Fin m → Fin p := fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hu' : Function.Injective u' := fun i j hij =>
      Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) (hu hij))
    let ψ' : Fin m → G := fun i => ψ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let z₀ : Fin p := u last
    let φ' : Fin p → G := fun z => if z = z₀ then 1 else φ z
    have hnot_u' : ∀ i : Fin m, u' i ≠ z₀ := by
      intro i hi
      have := hu hi
      exact Nat.ne_of_lt i.isLt (congrArg (Fin.val : Fin (m + 1) → Nat) this)
    have hLHS : foldFin p (preimageChoose u ψ φ) =
        foldFin p (fun z =>
          if z = z₀ then ψ last * preimageChoose u' ψ' φ' z
          else preimageChoose u' ψ' φ' z) := by
      apply foldFin_congr; intro z
      dsimp only [preimageChoose]
      by_cases hz : z = z₀
      · subst hz
        rw [if_pos rfl]
        cases h1 : findPreimage u z₀ with
        | inl q =>
          have hq : q.1 = last := hu q.2
          dsimp only; rw [hq]
          cases h2 : findPreimage u' z₀ with
          | inl q' => exact absurd q'.2 (hnot_u' q'.1)
          | inr _ => simp [φ']
        | inr hnone => exact absurd rfl (hnone last)
      · rw [if_neg hz]
        cases h1 : findPreimage u z with
        | inl q =>
          have hne_last : q.1 ≠ last := fun h => hz (by rw [← q.2, h])
          have hlt : q.1.val < m :=
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ q.1.isLt) (fun hv => hne_last (Fin.ext hv))
          cases h2 : findPreimage u' z with
          | inl q' =>
            have hqq : (⟨q'.1.val, Nat.lt_succ_of_lt q'.1.isLt⟩ : Fin (m + 1)) = q.1 :=
              hu (q'.2.trans q.2.symm)
            dsimp only [ψ']
            rw [hqq]
          | inr hnone' =>
            exact absurd q.2 (hnone' ⟨q.1.val, hlt⟩)
        | inr hnone =>
          cases h2 : findPreimage u' z with
          | inl q' => exact absurd q'.2 (hnone ⟨q'.1.val, Nat.lt_succ_of_lt q'.1.isLt⟩)
          | inr _ => simp [φ', hz]
    have hcomm_at : ∀ z : Fin p,
        ψ last * preimageChoose u' ψ' φ' z = preimageChoose u' ψ' φ' z * ψ last := by
      intro z
      dsimp only [preimageChoose]
      cases findPreimage u' z with
      | inl q => exact hcommψ last ⟨q.1.val, Nat.lt_succ_of_lt q.1.isLt⟩
      | inr _ =>
        dsimp only [φ']
        by_cases hz : z = z₀
        · simp [hz]
        · simp [hz, hcomm last z]
    rw [hLHS, foldFin_mul_at z₀ (ψ last) (preimageChoose u' ψ' φ') hcomm_at]
    have hcomm' : ∀ (i : Fin m) (j : Fin p), ψ' i * φ' j = φ' j * ψ' i := by
      intro i j
      dsimp only [φ']
      by_cases hj : j = z₀
      · simp [hj]
      · rw [if_neg hj]; exact hcomm ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j
    have hcommψ' : ∀ (i j : Fin m), ψ' i * ψ' j = ψ' j * ψ' i :=
      fun i j => hcommψ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    rw [ih u' hu' ψ' φ' hcomm' hcommψ']
    have hR1 : foldFin p (preimageChoose u' (fun _ => (1 : G)) φ') =
        foldFin p (preimageChoose u (fun _ => (1 : G)) φ) := by
      apply foldFin_congr; intro z
      dsimp only [preimageChoose]
      by_cases hz : z = z₀
      · subst hz
        cases h1 : findPreimage u z₀ with
        | inl _ =>
          cases h2 : findPreimage u' z₀ with
          | inl q' => exact absurd q'.2 (hnot_u' q'.1)
          | inr _ => simp [φ']
        | inr hnone => exact absurd rfl (hnone last)
      · cases h1 : findPreimage u z with
        | inl q =>
          have hne_last : q.1 ≠ last := fun h => hz (by rw [← q.2, h])
          have hlt : q.1.val < m :=
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ q.1.isLt) (fun hv => hne_last (Fin.ext hv))
          cases h2 : findPreimage u' z with
          | inl _ => rfl
          | inr hnone' => exact absurd q.2 (hnone' ⟨q.1.val, hlt⟩)
        | inr hnone =>
          cases h2 : findPreimage u' z with
          | inl q' => exact absurd q'.2 (hnone ⟨q'.1.val, Nat.lt_succ_of_lt q'.1.isLt⟩)
          | inr _ => simp [φ', hz]
    rw [hR1]
    have hcomm_L : ψ last * foldFin p (preimageChoose u (fun _ => (1 : G)) φ) =
        foldFin p (preimageChoose u (fun _ => (1 : G)) φ) * ψ last := by
      apply foldFin_comm_left; intro z
      dsimp only [preimageChoose]
      cases findPreimage u z with
      | inl _ => simp
      | inr _ => exact hcomm last z
    have hcomm_M : ψ last * foldFin m ψ' = foldFin m ψ' * ψ last := by
      apply foldFin_comm_left; intro i
      exact hcommψ last ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp only [foldFin]
    rw [← mul_assoc, hcomm_L, mul_assoc, hcomm_M, ← mul_assoc]

private def optVal {k : Nat} {G : Type} [Group G] (g : Fin k → G) : Option (Fin k) → G
  | none => 1
  | some a => g a

private def functorOfTuple {k : Nat} {G : Type} [Group G] (g : Fin k → G)
    (hcomm : ∀ a b : Fin k, g a * g b = g b * g a) : BoxFunctorToGroup k G where
  map := fun {m n} f => foldFin n (fun y => optVal g (f.lab y))
  map_id := fun n => foldFin_one n
  map_comp := fun {m n p} h f => by
    have hopt_comm : ∀ x y : Option (Fin k), optVal g x * optVal g y = optVal g y * optVal g x := by
      intro x y
      cases x <;> cases y <;> simp [optVal, hcomm]
    have h1 : foldFin p (fun z => optVal g ((boxComp h f).lab z)) =
        foldFin p (preimageChoose h.fn (fun y => optVal g (f.lab y)) (fun z => optVal g (h.lab z))) := by
      apply foldFin_congr; intro z
      dsimp only [boxComp, preimageChoose]
      cases findPreimage h.fn z <;> rfl
    rw [h1, foldFin_split_inj h.fn h.inj (fun y => optVal g (f.lab y)) (fun z => optVal g (h.lab z))
      (fun y z => hopt_comm (f.lab y) (h.lab z))
      (fun y₁ y₂ => hopt_comm (f.lab y₁) (f.lab y₂))]
    congr 1
    apply foldFin_congr; intro z
    dsimp only [preimageChoose]
    cases hz : findPreimage h.fn z with
    | inl q =>
      have hl : h.lab z = none := (h.lab_spec z).mp ⟨q.1, q.2⟩
      simp [hl, optVal]
    | inr _ => rfl

/-- Standard face inclusion `n → n + 1` labeling the new coordinate `n` by `a : Fin k`. -/
private def faceMorph (k n : Nat) (a : Fin k) : BoxMorph k n (n + 1) where
  fn i := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  inj _ _ h := Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) h)
  lab y := if y.val = n then some a else none
  lab_spec y := by
    constructor
    · rintro ⟨x, hx⟩
      have hne : y.val ≠ n := by
        rw [← hx]; exact Nat.ne_of_lt x.isLt
      simp [hne]
    · intro h
      by_cases hy : y.val = n
      · simp [hy] at h
      · exact ⟨⟨y.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt) hy⟩, Fin.ext rfl⟩

private theorem norm_perm_eq_one {k : Nat} (hk : 0 < k) {G : Type} [Group G]
    (F : BoxFunctorToGroup k G) (hnorm : ∀ n, F.map (allZeroMorph k hk n) = 1)
    {n : Nat} (e : Equiv.Perm (Fin n)) :
    F.map (permMorph k e) = 1 := by
  have hcomp : boxComp (permMorph k e) (allZeroMorph k hk n) = allZeroMorph k hk n := by
    apply boxMorph_ext
    · funext x; exact Fin.elim0 x
    · funext z
      exact boxComp_lab_of_eq (permMorph k e) (allZeroMorph k hk n) (y := e.symm z) (e.apply_symm_apply z)
  have h1 : F.map (permMorph k e) * F.map (allZeroMorph k hk n) = F.map (allZeroMorph k hk n) := by
    rw [← F.map_comp, hcomp]
  rw [hnorm n, mul_one] at h1
  exact h1

private theorem norm_face_zero {k : Nat} (hk : 0 < k) {G : Type} [Group G]
    (F : BoxFunctorToGroup k G) (hnorm : ∀ n, F.map (allZeroMorph k hk n) = 1) (n : Nat) :
    F.map (faceMorph k n ⟨0, hk⟩) = 1 := by
  have hcomp : boxComp (faceMorph k n ⟨0, hk⟩) (allZeroMorph k hk n) = allZeroMorph k hk (n + 1) := by
    apply boxMorph_ext
    · funext x; exact Fin.elim0 x
    · funext z
      by_cases hz : z.val = n
      · have hne : ∀ y : Fin n, (faceMorph k n ⟨0, hk⟩).fn y ≠ z := by
          intro y hy
          have : y.val = n := (congrArg Fin.val hy).trans hz
          exact Nat.ne_of_lt y.isLt this
        rw [boxComp_lab_of_ne (faceMorph k n ⟨0, hk⟩) (allZeroMorph k hk n) hne]
        simp [faceMorph, hz, allZeroMorph]
      · have hlt : z.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z.isLt) hz
        have heq : (faceMorph k n ⟨0, hk⟩).fn ⟨z.val, hlt⟩ = z := Fin.ext rfl
        rw [boxComp_lab_of_eq (faceMorph k n ⟨0, hk⟩) (allZeroMorph k hk n) heq]
        rfl
  have h1 : F.map (faceMorph k n ⟨0, hk⟩) * F.map (allZeroMorph k hk n) =
      F.map (allZeroMorph k hk (n + 1)) := by
    rw [← F.map_comp, hcomp]
  rw [hnorm n, hnorm (n + 1), mul_one] at h1
  exact h1

private theorem face_swap_comm (k n : Nat) (a b : Fin k) :
    boxComp (permMorph k (finSwap ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
      (boxComp (faceMorph k (n + 1) b) (faceMorph k n a)) =
    boxComp (faceMorph k (n + 1) a) (faceMorph k n b) := by
  let idx0 : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
  let idx1 : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  let τ := finSwap idx0 idx1
  apply boxMorph_ext
  · funext x
    dsimp only [boxComp, permMorph, faceMorph, τ, finSwap]
    have h1 : x.val ≠ n := Nat.ne_of_lt x.isLt
    have h2 : x.val ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt x.isLt)
    simp [h1, h2]
  · funext z
    by_cases hz1 : z = idx1
    · subst hz1
      have hτ : (permMorph k τ).fn idx0 = idx1 := finSwap_self idx0 idx1
      rw [boxComp_lab_of_eq (permMorph k τ) _ hτ]
      have hf1 : (faceMorph k (n + 1) b).fn ⟨n, Nat.lt_succ_self n⟩ = idx0 := Fin.ext rfl
      rw [boxComp_lab_of_eq (faceMorph k (n + 1) b) (faceMorph k n a) hf1]
      have hne : ∀ y : Fin (n + 1), (faceMorph k (n + 1) a).fn y ≠ idx1 := by
        intro y hy
        exact Nat.ne_of_lt y.isLt (congrArg Fin.val hy)
      rw [boxComp_lab_of_ne (faceMorph k (n + 1) a) (faceMorph k n b) hne]
      simp [faceMorph, idx1]
    · by_cases hz0 : z = idx0
      · subst hz0
        have hτ : (permMorph k τ).fn idx1 = idx0 := finSwap_other idx0 idx1
        rw [boxComp_lab_of_eq (permMorph k τ) _ hτ]
        have hne : ∀ y : Fin (n + 1), (faceMorph k (n + 1) b).fn y ≠ idx1 := by
          intro y hy
          exact Nat.ne_of_lt y.isLt (congrArg Fin.val hy)
        rw [boxComp_lab_of_ne (faceMorph k (n + 1) b) (faceMorph k n a) hne]
        have hf1 : (faceMorph k (n + 1) a).fn ⟨n, Nat.lt_succ_self n⟩ = idx0 := Fin.ext rfl
        rw [boxComp_lab_of_eq (faceMorph k (n + 1) a) (faceMorph k n b) hf1]
        simp [faceMorph, idx1]
      · have hlt1 : z.val < n + 1 :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z.isLt) (fun hv => hz1 (Fin.ext hv))
        have hlt0 : z.val < n :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt1) (fun hv => hz0 (Fin.ext hv))
        have hτ : (permMorph k τ).fn z = z := by
          dsimp [permMorph, τ, finSwap]; simp [hz0, hz1]
        rw [boxComp_lab_of_eq (permMorph k τ) _ hτ]
        have hf1 : (faceMorph k (n + 1) b).fn ⟨z.val, hlt1⟩ = z := Fin.ext rfl
        have hf2 : (faceMorph k (n + 1) a).fn ⟨z.val, hlt1⟩ = z := Fin.ext rfl
        rw [boxComp_lab_of_eq (faceMorph k (n + 1) b) (faceMorph k n a) hf1,
            boxComp_lab_of_eq (faceMorph k (n + 1) a) (faceMorph k n b) hf2]
        have hne0 : z.val ≠ n := Nat.ne_of_lt hlt0
        simp [faceMorph, hne0]

private theorem norm_face_eq_single {k : Nat} (hk : 0 < k) {G : Type} [Group G]
    (F : BoxFunctorToGroup k G) (hnorm : ∀ n, F.map (allZeroMorph k hk n) = 1)
    (n : Nat) (a : Fin k) :
    F.map (faceMorph k n a) = F.map (singleLabelMorph k a) := by
  induction n with
  | zero =>
    have heq : faceMorph k 0 a = singleLabelMorph k a := by
      apply boxMorph_ext
      · funext x; exact Fin.elim0 x
      · funext y
        simp [faceMorph, singleLabelMorph]
    rw [heq]
  | succ m ih =>
    have hsw := face_swap_comm k m a ⟨0, hk⟩
    have hF := congrArg F.map hsw
    rw [F.map_comp, F.map_comp, F.map_comp,
      norm_perm_eq_one hk F hnorm,
      norm_face_zero hk F hnorm (m + 1),
      norm_face_zero hk F hnorm m,
      one_mul, one_mul, mul_one] at hF
    rw [← hF, ih]

private theorem norm_single_comm {k : Nat} (hk : 0 < k) {G : Type} [Group G]
    (F : BoxFunctorToGroup k G) (hnorm : ∀ n, F.map (allZeroMorph k hk n) = 1)
    (a b : Fin k) :
    F.map (singleLabelMorph k a) * F.map (singleLabelMorph k b) =
    F.map (singleLabelMorph k b) * F.map (singleLabelMorph k a) := by
  have hsw := face_swap_comm k 0 a b
  have hF := congrArg F.map hsw
  rw [F.map_comp, F.map_comp, F.map_comp,
    norm_perm_eq_one hk F hnorm, one_mul,
    norm_face_eq_single hk F hnorm 1 b,
    norm_face_eq_single hk F hnorm 0 a,
    norm_face_eq_single hk F hnorm 1 a,
    norm_face_eq_single hk F hnorm 0 b] at hF
  exact hF.symm

/-- Find an element of `Fin n` with `f.lab y ≠ none`, given `m < n`. -/
private def findUnmatched {k m n : Nat} (f : BoxMorph k m n) (hmn : m < n) :
    { y : Fin n // f.lab y ≠ none } :=
  let rec go : (r : Nat) → (hr : r ≤ n) →
      PSum { y : Fin n // f.lab y ≠ none } (∀ y : Fin n, y.val < r → f.lab y = none)
    | 0, _ => PSum.inr (fun y hy => absurd hy (Nat.not_lt_zero y.val))
    | r' + 1, hr =>
      let y0 : Fin n := ⟨r', hr⟩
      if h : f.lab y0 = none then
        match go r' (Nat.le_of_lt hr) with
        | PSum.inl found => PSum.inl found
        | PSum.inr hall => PSum.inr (fun y hy => by
            by_cases heq : y.val = r'
            · have : y = y0 := Fin.ext heq
              rw [this]; exact h
            · exact hall y (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hy) heq))
      else PSum.inl ⟨y0, h⟩
  match go n (Nat.le_refl n) with
  | PSum.inl found => found
  | PSum.inr hall =>
    have hcontra : False := by
      have hsurj : ∀ y : Fin n, ∃ x : Fin m, f.fn x = y :=
        fun y => (f.lab_spec y).mpr (hall y y.isLt)
      let inv : Fin n → Fin m := fun y =>
        match findPreimage f.fn y with
        | PSum.inl ⟨x, _⟩ => x
        | PSum.inr hnone =>
          have hc : False := by rcases hsurj y with ⟨x, hx⟩; exact hnone x hx
          False.elim hc
      have hinv_inj : Function.Injective inv := by
        intro y₁ y₂ heq
        have h1 : f.fn (inv y₁) = y₁ := by
          dsimp only [inv]
          cases h : findPreimage f.fn y₁ with
          | inl q => exact q.2
          | inr hnone => exfalso; rcases hsurj y₁ with ⟨x, hx⟩; exact hnone x hx
        have h2 : f.fn (inv y₂) = y₂ := by
          dsimp only [inv]
          cases h : findPreimage f.fn y₂ with
          | inl q => exact q.2
          | inr hnone => exfalso; rcases hsurj y₂ with ⟨x, hx⟩; exact hnone x hx
        rw [← h1, ← h2, heq]
      exact Nat.not_le_of_gt hmn (fin_inj_le inv hinv_inj)
    False.elim hcontra

private theorem norm_functor_eq {k : Nat} (hk : 0 < k) {G : Type} [Group G]
    (F₁ F₂ : BoxFunctorToGroup k G)
    (h1 : ∀ n, F₁.map (allZeroMorph k hk n) = 1)
    (h2 : ∀ n, F₂.map (allZeroMorph k hk n) = 1)
    (hgen : ∀ a : Fin k, F₁.map (singleLabelMorph k a) = F₂.map (singleLabelMorph k a)) :
    F₁ = F₂ := by
  have hmap : ∀ (d m n : Nat) (f : BoxMorph k m n), m + d = n → F₁.map f = F₂.map f := by
    intro d
    induction d with
    | zero =>
      intro m n f hmn
      have hEq : m = n := by omega
      subst hEq
      have hf : f = permMorph k (equivOfInj f.fn f.inj) := by
        apply boxMorph_ext
        · rfl
        · funext y
          exact (f.lab_spec y).mp (fin_inj_surj f.fn f.inj y)
      rw [hf, norm_perm_eq_one hk F₁ h1, norm_perm_eq_one hk F₂ h2]
    | succ d' ih =>
      intro m n f hmn
      cases n with
      | zero => omega
      | succ n' =>
        have hlt : m < n' + 1 := by omega
        let u := findUnmatched f hlt
        cases hu_lab : f.lab u.1 with
        | none => exact absurd hu_lab u.2
        | some a =>
          let last : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
          let τ := finSwap u.1 last
          let f' := boxComp (permMorph k τ) f
          have hf'_last_ne : ∀ x : Fin m, f'.fn x ≠ last := by
            intro x hx
            have hfx : f.fn x = u.1 := by
              have hτ : τ (f.fn x) = τ u.1 := hx.trans (finSwap_self u.1 last).symm
              exact τ.injective hτ
            have hnone : f.lab u.1 = none := (f.lab_spec u.1).mp ⟨x, hfx⟩
            exact u.2 hnone
          let f_rest : BoxMorph k m n' :=
            { fn := fun x =>
                ⟨(f'.fn x).val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (f'.fn x).isLt)
                  (fun hv => hf'_last_ne x (Fin.ext hv))⟩
              inj := fun x₁ x₂ hx => f'.inj (Fin.ext (congrArg (Fin.val : Fin n' → Nat) hx))
              lab := fun y => f'.lab ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
              lab_spec := fun y => by
                constructor
                · rintro ⟨x, hx⟩
                  have : f'.fn x = ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
                    Fin.ext (congrArg (Fin.val : Fin n' → Nat) hx)
                  exact (f'.lab_spec _).mp ⟨x, this⟩
                · intro hnone
                  rcases (f'.lab_spec _).mpr hnone with ⟨x, hx⟩
                  exact ⟨x, Fin.ext (congrArg (Fin.val : Fin (n' + 1) → Nat) hx)⟩ }
          have hf'_factor : f' = boxComp (faceMorph k n' a) f_rest := by
            apply boxMorph_ext
            · funext x; exact Fin.ext rfl
            · funext z
              by_cases hz : z.val = n'
              · have hz_eq : z = last := Fin.ext hz
                subst hz_eq
                have hne : ∀ y : Fin n', (faceMorph k n' a).fn y ≠ last :=
                  fun y hy => Nat.ne_of_lt y.isLt (congrArg Fin.val hy)
                rw [boxComp_lab_of_ne (faceMorph k n' a) f_rest hne]
                have hτ : (permMorph k τ).fn u.1 = last := finSwap_self u.1 last
                dsimp only [f']
                rw [boxComp_lab_of_eq (permMorph k τ) f hτ, hu_lab]
                simp [faceMorph, hz]
              · have hltz : z.val < n' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z.isLt) hz
                have hfeq : (faceMorph k n' a).fn ⟨z.val, hltz⟩ = z := Fin.ext rfl
                rw [boxComp_lab_of_eq (faceMorph k n' a) f_rest hfeq]
          have hF1 : F₁.map f = F₁.map f' := by
            dsimp only [f']
            rw [F₁.map_comp, norm_perm_eq_one hk F₁ h1, one_mul]
          have hF2 : F₂.map f = F₂.map f' := by
            dsimp only [f']
            rw [F₂.map_comp, norm_perm_eq_one hk F₂ h2, one_mul]
          rw [hF1, hF2, hf'_factor, F₁.map_comp, F₂.map_comp,
            norm_face_eq_single hk F₁ h1 n' a,
            norm_face_eq_single hk F₂ h2 n' a,
            hgen a, ih m n' f_rest (by omega)]
  cases F₁; cases F₂
  congr
  funext m n f
  exact hmap (n - m) m n f (Nat.add_sub_of_le (fin_inj_le f.fn f.inj))

private theorem universal_pi1 (k : Nat) (hk : 0 < k) (G : Type) [Group G] (g : Fin k → G)
    (hg0 : g ⟨0, hk⟩ = 1) (hcomm : ∀ a b : Fin k, g a * g b = g b * g a) :
    ∃! F : BoxFunctorToGroup k G,
      (∀ n, F.map (allZeroMorph k hk n) = 1) ∧
      (∀ a : Fin k, F.map (singleLabelMorph k a) = g a) := by
  let F := functorOfTuple g hcomm
  have hnorm : ∀ n, F.map (allZeroMorph k hk n) = 1 := by
    intro n
    dsimp only [F, functorOfTuple, allZeroMorph]
    have h1 : foldFin n (fun _ : Fin n => optVal g (some ⟨0, hk⟩)) =
        foldFin n (fun _ : Fin n => (1 : G)) := by
      apply foldFin_congr; intro _; simp [optVal, hg0]
    rw [h1, foldFin_one]
  have hgen : ∀ a : Fin k, F.map (singleLabelMorph k a) = g a := by
    intro a
    simp [F, functorOfTuple, singleLabelMorph, foldFin, optVal]
  refine ⟨F, ⟨hnorm, hgen⟩, ?_⟩
  rintro F' ⟨hnorm', hgen'⟩
  exact norm_functor_eq hk F' F hnorm' hnorm (fun a => (hgen' a).trans (hgen a).symm)

private theorem noncontractible_ge_two (k : Nat) (hk : 2 ≤ k) :
    ∃ (G : Type) (_ : Group G) (F : BoxFunctorToGroup k G),
      (∀ n, F.map (allZeroMorph k (Nat.lt_of_lt_of_le (by decide) hk) n) = 1) ∧
      ∃ f : BoxMorph k 0 1, F.map f ≠ 1 := by
  let boolGroup : Group Bool :=
    { mul := xor
      one := false
      inv := id
      mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
      one_mul := fun a => by cases a <;> rfl
      mul_one := fun a => by cases a <;> rfl
      inv_mul_cancel := fun a => by cases a <;> rfl }
  let : Group Bool := boolGroup
  let hk0 : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
  let g : Fin k → Bool := fun a => decide (a.val ≠ 0)
  have hg0 : g ⟨0, hk0⟩ = 1 := rfl
  have hcomm : ∀ a b : Fin k, g a * g b = g b * g a := by
    intro a b
    change xor (g a) (g b) = xor (g b) (g a)
    cases g a <;> cases g b <;> rfl
  rcases universal_pi1 k hk0 Bool g hg0 hcomm with ⟨F, ⟨hnorm, hgen⟩, _⟩
  refine ⟨Bool, boolGroup, F, hnorm, singleLabelMorph k ⟨1, hk⟩, ?_⟩
  rw [hgen ⟨1, hk⟩]
  change true ≠ false
  decide

end OMA.P_mo_496911

theorem OMA.solution : type_of% @OMA.S_mo_496911.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m n f
    exact ⟨OMA.P_mo_496911.boxComp_id_left k m n f, OMA.P_mo_496911.boxComp_id_right k m n f⟩
  · exact OMA.P_mo_496911.boxComp_assoc
  · exact OMA.P_mo_496911.box0_eq_dim
  · exact OMA.P_mo_496911.box0_equiv_perm
  · exact OMA.P_mo_496911.box1_initial
  · intro k hk G _ F hnorm
    exact ⟨hnorm 1, OMA.P_mo_496911.norm_single_comm hk F hnorm⟩
  · intro k hk G _ g hg0 hcomm
    exact OMA.P_mo_496911.universal_pi1 k hk G g hg0 hcomm
  · exact OMA.P_mo_496911.noncontractible_ge_two
