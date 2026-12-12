import OMAStatements.S_mo_180600

namespace OMA.P_mo_180600

open OMA.S_mo_180600

/-! ### Part 1: Elementary `finSum` and `finCount` lemmas -/

private theorem finSum_const (n : Nat) (c : Int) :
    finSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    grind

private theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

private theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

private theorem finSum_mul_const (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc)]
    grind

private theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    grind

private theorem finSum_nonpos {n : Nat} {f : Fin n → Int} (h : ∀ i, f i ≤ 0) :
    finSum n f ≤ 0 := by
  have h0 : finSum n (fun _ => (0 : Int)) = 0 := by
    rw [finSum_const]; grind
  rw [← h0]
  exact finSum_le h

private theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [finSum_const]
    grind
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finCount_eq_finSum (n : Nat) (p : Fin n → Bool) :
    (finCount n p : Int) = finSum n (fun i => if p i then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finCount, finSum]
    have h1 := ih (fun i => p i.castSucc)
    cases p ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> grind

private theorem finSum_ite_eq {n : Nat} (a : Fin n) (c : Int) :
    finSum n (fun i => if a == i then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases ha : a.val = n
    · have haeq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ha
      subst haeq
      have hz : finSum n (fun i : Fin n => if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) == i.castSucc then c else 0) = 0 := by
        have hEq : (fun i : Fin n => if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) == i.castSucc then c else 0) =
            (fun _ => (0 : Int)) := by
          funext i
          have hne : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) == i.castSucc) = false := by
            cases h : ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) == i.castSucc)
            · rfl
            · exfalso
              have := eq_of_beq h
              have : n = i.val := congrArg Fin.val this
              omega
          simp [hne]
        rw [hEq, finSum_const]
        grind
      rw [hz]
      simp
    · have hlt : a.val < n := by omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have hcast : a'.castSucc = a := Fin.ext rfl
      have htail : (a == ⟨n, Nat.lt_succ_self n⟩) = false := by
        cases h : (a == ⟨n, Nat.lt_succ_self n⟩)
        · rfl
        · exfalso
          have := eq_of_beq h
          have : a.val = n := congrArg Fin.val this
          omega
      have hhead : finSum n (fun i : Fin n => if a == i.castSucc then c else 0) =
          finSum n (fun i : Fin n => if a' == i then c else 0) := by
        congr 1
        funext i
        rw [← hcast]
        by_cases h : a' = i
        · subst h; simp
        · have h1 : (a' == i) = false := by
            cases hb : (a' == i)
            · rfl
            · exact absurd (eq_of_beq hb) h
          have h2 : (a'.castSucc == i.castSucc) = false := by
            cases hb : (a'.castSucc == i.castSucc)
            · rfl
            · exfalso
              have := congrArg Fin.val (eq_of_beq hb)
              exact h (Fin.ext this)
          simp [h1, h2]
      rw [hhead, ih a', htail]
      simp

private theorem finSum_ite_inj {m n : Nat} (g : Fin m → Fin n)
    (hinj : ∀ a b, g a = g b → a = b) (v : Fin n) (c : Int) :
    finSum m (fun k => if g k == v then c else 0) =
      if ∃ k, g k = v then c else 0 := by
  by_cases hex : ∃ k, g k = v
  · rcases hex with ⟨k0, hk0⟩
    rw [if_pos ⟨k0, hk0⟩]
    have hEq : (fun k => if g k == v then c else 0) = (fun k => if k0 == k then c else 0) := by
      funext k
      by_cases hk : k0 = k
      · subst hk; simp [hk0]
      · have h1 : (k0 == k) = false := by
          cases hb : (k0 == k)
          · rfl
          · exact absurd (eq_of_beq hb) hk
        have h2 : (g k == v) = false := by
          cases hb : (g k == v)
          · rfl
          · exfalso
            have hgv : g k = v := eq_of_beq hb
            exact hk (hinj k0 k (hk0.trans hgv.symm))
        simp [h1, h2]
    rw [hEq, finSum_ite_eq]
  · rw [if_neg hex]
    have hEq : (fun k => if g k == v then c else 0) = (fun _ => (0 : Int)) := by
      funext k
      have hne : (g k == v) = false := by
        cases hb : (g k == v)
        · rfl
        · exact absurd ⟨k, eq_of_beq hb⟩ hex
      simp [hne]
    rw [hEq, finSum_const]
    grind

private theorem finSum_image_eq {m n : Nat} (g : Fin m → Fin n)
    (hinj : ∀ a b, g a = g b → a = b) (q : Fin n → Bool)
    (hq : ∀ v, q v = true ↔ ∃ k, g k = v) (h : Fin n → Int) :
    finSum m (fun k => h (g k)) = finSum n (fun v => if q v then h v else 0) := by
  have hL : finSum m (fun k => h (g k)) =
      finSum m (fun k => finSum n (fun v => if g k == v then h v else 0)) := by
    congr 1
    funext k
    have hEq : (fun v => if g k == v then h v else 0) =
        (fun v => if g k == v then h (g k) else 0) := by
      funext v
      cases hb : (g k == v)
      · rfl
      · simp [eq_of_beq hb]
    rw [hEq, finSum_ite_eq]
  rw [hL, finSum_swap]
  congr 1
  funext v
  rw [finSum_ite_inj g hinj v (h v)]
  cases hqv : q v
  · rw [if_neg]
    · rfl
    · intro hex; have := (hq v).mpr hex; rw [hqv] at this; cases this
  · rw [if_pos ((hq v).mp hqv)]
    rfl

private theorem finSum_shift {n : Nat} (hn : 1 ≤ n) (f : Fin n → Int) :
    finSum n (fun k => f ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩) = finSum n f := by
  let g : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  have hinj : ∀ a b : Fin n, g a = g b → a = b := by
    intro a b hab
    have hval : (a.val + 1) % n = (b.val + 1) % n := congrArg Fin.val hab
    apply Fin.ext
    by_cases ha : a.val + 1 < n <;> by_cases hb : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
    · have hbeq : b.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt ha, hbeq, Nat.mod_self] at hval; omega
    · have haeq : a.val + 1 = n := by omega
      rw [haeq, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
    · omega
  have hsurj : ∀ v : Fin n, true = true ↔ ∃ k : Fin n, g k = v := by
    intro v
    constructor
    · intro _
      by_cases hv : v.val = 0
      · refine ⟨⟨n - 1, by omega⟩, Fin.ext ?_⟩
        dsimp [g]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self, hv]
      · refine ⟨⟨v.val - 1, by omega⟩, Fin.ext ?_⟩
        dsimp [g]
        have h1 : v.val - 1 + 1 = v.val := by omega
        rw [h1, Nat.mod_eq_of_lt v.isLt]
    · intro _; rfl
  have hres := finSum_image_eq g hinj (fun _ => true) hsurj f
  simpa using hres

/-! ### Part 2: Euler's face-size theorem and 12-pentagon lower bound -/

private theorem euler_small_face :
    ∀ M : PlanarCubicMap, ∃ f : Fin M.F, M.sides f ≤ 5 := by
  intro M
  by_cases hex : ∃ f : Fin M.F, M.sides f ≤ 5
  · exact hex
  · exfalso
    have hall : ∀ f : Fin M.F, (6 : Int) - (M.sides f : Int) ≤ 0 := by
      intro f
      have hgt : ¬ M.sides f ≤ 5 := fun h => hex ⟨f, h⟩
      omega
    have hle := finSum_nonpos hall
    rw [M.euler] at hle
    omega

private theorem twelve_pentagons :
    ∀ M : PlanarCubicMap, noSmallFaces M → 12 ≤ finCount M.F (isPentagon M) := by
  intro M hno
  have hle : finSum M.F (fun f => (6 : Int) - (M.sides f : Int)) ≤
      finSum M.F (fun f => if isPentagon M f then 1 else 0) := by
    apply finSum_le
    intro f
    have h5 := hno f
    unfold isPentagon
    by_cases heq : M.sides f = 5
    · simp [heq]
    · have hne : (M.sides f == 5) = false := by
        cases hb : (M.sides f == 5)
        · rfl
        · exact absurd (eq_of_beq hb) heq
      simp [hne]
      omega
  rw [M.euler, ← finCount_eq_finSum] at hle
  omega

/-! ### Part 3: Independent-set cycle bound and Wernicke's discharging theorem -/

private theorem cycle_indep_bound :
    ∀ M : PlanarCubicMap,
      (∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5) →
      ∀ f : Fin M.F, 2 ≤ M.sides f → 2 * pentNeighbors M f ≤ M.sides f := by
  intro M hno55 f h2
  let d := M.sides f
  let p : Fin d → Bool := fun k => isPentagon M (M.nbr f k)
  let pInt : Fin d → Int := fun k => if p k then 1 else 0
  let pShift : Fin d → Int := fun k => pInt ⟨(k.val + 1) % d, Nat.mod_lt _ (M.sides_pos f)⟩
  have hpair : ∀ k : Fin d, pInt k + pShift k ≤ 1 := by
    intro k
    dsimp only [pInt, pShift, p, isPentagon]
    by_cases h1 : M.sides (M.nbr f k) = 5
    · have hadj := M.trivalent_cycle f k
      have hnot5 := hno55 _ _ hadj h1
      have hne : (M.sides (M.nbr f ⟨(k.val + 1) % d, Nat.mod_lt _ (M.sides_pos f)⟩) == 5) = false := by
        cases hb : (M.sides (M.nbr f ⟨(k.val + 1) % d, Nat.mod_lt _ (M.sides_pos f)⟩) == 5)
        · rfl
        · exact absurd (eq_of_beq hb) hnot5
      simp [h1, hne]
    · have hne : (M.sides (M.nbr f k) == 5) = false := by
        cases hb : (M.sides (M.nbr f k) == 5)
        · rfl
        · exact absurd (eq_of_beq hb) h1
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      by_cases hnext : (M.sides (M.nbr f ⟨(k.val + 1) % d, Nat.mod_lt _ (M.sides_pos f)⟩) == 5) = true
      · simp [hnext]
      · simp [hnext]
  have hsum : finSum d (fun k => pInt k + pShift k) ≤ (d : Int) := by
    have h1 := finSum_le hpair
    rw [finSum_const] at h1
    grind
  rw [finSum_add, finSum_shift (M.sides_pos f) pInt] at hsum
  have hcnt : (pentNeighbors M f : Int) = finSum d pInt := finCount_eq_finSum d p
  rw [← hcnt] at hsum
  dsimp only [d] at hsum
  omega

private theorem wernicke_discharging :
    ∀ M : PlanarCubicMap, noSmallFaces M →
      ∃ u v : Fin M.F, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6 := by
  intro M hno
  by_cases hex : ∃ u v : Fin M.F, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6
  · exact hex
  · exfalso
    have hge7 : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → 7 ≤ M.sides v := by
      intro u v hadj hu5
      have hnot : ¬ M.sides v ≤ 6 := fun h => hex ⟨u, v, hadj, hu5, h⟩
      omega
    have hno55 : ∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5 := by
      intro u v hadj hu5
      have := hge7 u v hadj hu5
      omega
    let flow : Fin M.F → Fin M.F → Int := fun u v =>
      if M.adj u v && isPentagon M u then 1 else 0
    have hout : ∀ u : Fin M.F, finSum M.F (flow u) = if isPentagon M u then (M.sides u : Int) else 0 := by
      intro u
      unfold isPentagon
      by_cases hu5 : M.sides u = 5
      · have hEq : flow u = fun v => if M.adj u v then (1 : Int) else 0 := by
          funext v; dsimp [flow, isPentagon]; simp [hu5]
        rw [hEq, ← finSum_image_eq (M.nbr u) (M.nbr_inj u) (M.adj u) (M.adj_iff u) (fun _ => 1)]
        rw [finSum_const]
        simp [hu5]
      · have hne : (M.sides u == 5) = false := by
          cases hb : (M.sides u == 5)
          · rfl
          · exact absurd (eq_of_beq hb) hu5
        have hEq : flow u = fun _ => (0 : Int) := by
          funext v; dsimp [flow, isPentagon]; simp [hne]
        rw [hEq, finSum_const]
        simp [hne]
    have hin : ∀ v : Fin M.F, finSum M.F (fun u => flow u v) = (pentNeighbors M v : Int) := by
      intro v
      unfold pentNeighbors
      rw [finCount_eq_finSum]
      have h1 := finSum_image_eq (M.nbr v) (M.nbr_inj v) (M.adj v) (M.adj_iff v)
        (fun u => if isPentagon M u then (1 : Int) else 0)
      rw [h1]
      congr 1
      funext u
      dsimp [flow]
      rw [M.adj_symm u v]
      cases M.adj v u <;> cases isPentagon M u <;> rfl
    let ch1 : Fin M.F → Int := fun f =>
      5 * (6 - (M.sides f : Int)) - finSum M.F (flow f) + finSum M.F (fun u => flow u f)
    have htotal : finSum M.F ch1 = 60 := by
      dsimp only [ch1]
      rw [finSum_add, finSum_sub, finSum_mul_const, M.euler, finSum_swap]
      grind
    have hnonpos : ∀ f : Fin M.F, ch1 f ≤ 0 := by
      intro f
      dsimp only [ch1]
      rw [hout f, hin f]
      have hf5 := hno f
      by_cases h5 : M.sides f = 5
      · have hpn0 : pentNeighbors M f = 0 := by
          have hz : (pentNeighbors M f : Int) = 0 := by
            rw [← hin f]
            have hEq : (fun u => flow u f) = (fun _ => (0 : Int)) := by
              funext u; dsimp [flow, isPentagon]
              by_cases ha : M.adj u f = true
              · by_cases hu : M.sides u = 5
                · exact absurd h5 (hno55 u f ha hu)
                · have hne : (M.sides u == 5) = false := by
                    cases hb : (M.sides u == 5)
                    · rfl
                    · exact absurd (eq_of_beq hb) hu
                  simp [ha, hne]
              · have haf : M.adj u f = false := by
                  cases hb : M.adj u f
                  · rfl
                  · exact absurd hb ha
                simp [haf]
            rw [hEq, finSum_const]; grind
          omega
        unfold isPentagon
        simp [h5, hpn0]
      · by_cases h6 : M.sides f = 6
        · have hpn0 : pentNeighbors M f = 0 := by
            have hz : (pentNeighbors M f : Int) = 0 := by
              rw [← hin f]
              have hEq : (fun u => flow u f) = (fun _ => (0 : Int)) := by
                funext u; dsimp [flow, isPentagon]
                by_cases ha : M.adj u f = true
                · by_cases hu : M.sides u = 5
                  · have := hge7 u f ha hu
                    omega
                  · have hne : (M.sides u == 5) = false := by
                      cases hb : (M.sides u == 5)
                      · rfl
                      · exact absurd (eq_of_beq hb) hu
                    simp [ha, hne]
                · have haf : M.adj u f = false := by
                    cases hb : M.adj u f
                    · rfl
                    · exact absurd hb ha
                  simp [haf]
              rw [hEq, finSum_const]; grind
            omega
          unfold isPentagon
          simp [h6, hpn0]
        · have h7 : 7 ≤ M.sides f := by omega
          have hne : (M.sides f == 5) = false := by
            cases hb : (M.sides f == 5)
            · rfl
            · exact absurd (eq_of_beq hb) h5
          have hbd := cycle_indep_bound M hno55 f (by omega)
          unfold isPentagon
          simp [hne]
          omega
    have hle := finSum_nonpos hnonpos
    rw [htotal] at hle
    omega

/-! ### Part 4: Boolean verification helper and explicit Cube & Dodecahedron witnesses -/

private def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p i.castSucc) && p ⟨n, Nat.lt_succ_self n⟩

private theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} (h : allFin n p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      rw [this]; exact h.2
    · let i' : Fin n := ⟨i.val, by omega⟩
      have : i'.castSucc = i := Fin.ext rfl
      rw [← this]; exact ih h.1 i'

private def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyFin n (fun i => p i.castSucc) || p ⟨n, Nat.lt_succ_self n⟩

private theorem anyFin_eq_true_iff {n : Nat} {p : Fin n → Bool} :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · rintro ⟨i, hi⟩
      by_cases h : i.val = n
      · right; have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h; rwa [← this]
      · left; exact ⟨⟨i.val, by omega⟩, hi⟩

private def cubeNbr (f : Fin 6) (k : Fin 4) : Fin 6 :=
  match f.val, k.val with
  | 0, 0 => ⟨2, by omega⟩ | 0, 1 => ⟨3, by omega⟩ | 0, 2 => ⟨4, by omega⟩ | 0, _ => ⟨5, by omega⟩
  | 1, 0 => ⟨2, by omega⟩ | 1, 1 => ⟨5, by omega⟩ | 1, 2 => ⟨4, by omega⟩ | 1, _ => ⟨3, by omega⟩
  | 2, 0 => ⟨0, by omega⟩ | 2, 1 => ⟨5, by omega⟩ | 2, 2 => ⟨1, by omega⟩ | 2, _ => ⟨3, by omega⟩
  | 3, 0 => ⟨0, by omega⟩ | 3, 1 => ⟨2, by omega⟩ | 3, 2 => ⟨1, by omega⟩ | 3, _ => ⟨4, by omega⟩
  | 4, 0 => ⟨0, by omega⟩ | 4, 1 => ⟨3, by omega⟩ | 4, 2 => ⟨1, by omega⟩ | 4, _ => ⟨5, by omega⟩
  | _, 0 => ⟨0, by omega⟩ | _, 1 => ⟨4, by omega⟩ | _, 2 => ⟨1, by omega⟩ | _, _ => ⟨2, by omega⟩

private def cubeAdj (u v : Fin 6) : Bool :=
  anyFin 4 (fun k => cubeNbr u k == v)

private def cubeMap : PlanarCubicMap where
  F := 6
  sides := fun _ => 4
  adj := cubeAdj
  nbr := cubeNbr
  sides_pos := fun _ => by omega
  adj_symm := by
    have h := allFin_eq_true (n := 6)
      (p := fun u => allFin 6 (fun v => cubeAdj u v == cubeAdj v u)) rfl
    intro u v
    exact eq_of_beq (allFin_eq_true (h u) v)
  adj_irrefl := by
    have h := allFin_eq_true (n := 6) (p := fun u => !cubeAdj u u) rfl
    intro u
    have hu := h u
    cases hc : cubeAdj u u
    · rfl
    · rw [hc] at hu; cases hu
  nbr_inj := by
    have h := allFin_eq_true (n := 6)
      (p := fun f => allFin 4 (fun a => allFin 4 (fun b => !(cubeNbr f a == cubeNbr f b) || (a == b)))) rfl
    intro f a b hab
    have hfab := allFin_eq_true (allFin_eq_true (h f) a) b
    simp [hab] at hfab
    exact hfab
  adj_iff := by
    intro u v
    dsimp [cubeAdj]
    rw [anyFin_eq_true_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, eq_of_beq hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; exact beq_self_eq_true _⟩
  trivalent_cycle := by
    have h := allFin_eq_true (n := 6)
      (p := fun f => allFin 4 (fun k =>
        cubeAdj (cubeNbr f k) (cubeNbr f ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩))) rfl
    intro f k
    exact allFin_eq_true (h f) k
  euler := rfl

private def dodecNbr (f : Fin 12) (k : Fin 5) : Fin 12 :=
  if h0 : f.val = 0 then
    ⟨k.val + 1, by omega⟩
  else if h1 : f.val ≤ 5 then
    let i := f.val - 1
    match k.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨(i + 4) % 5 + 1, by omega⟩
    | 2 => ⟨(i + 4) % 5 + 6, by omega⟩
    | 3 => ⟨i + 6, by omega⟩
    | _ => ⟨(i + 1) % 5 + 1, by omega⟩
  else if h2 : f.val ≤ 10 then
    let i := f.val - 6
    match k.val with
    | 0 => ⟨11, by omega⟩
    | 1 => ⟨(i + 1) % 5 + 6, by omega⟩
    | 2 => ⟨(i + 1) % 5 + 1, by omega⟩
    | 3 => ⟨i + 1, by omega⟩
    | _ => ⟨(i + 4) % 5 + 6, by omega⟩
  else
    match k.val with
    | 0 => ⟨6, by omega⟩
    | 1 => ⟨10, by omega⟩
    | 2 => ⟨9, by omega⟩
    | 3 => ⟨8, by omega⟩
    | _ => ⟨7, by omega⟩

private def dodecAdj (u v : Fin 12) : Bool :=
  anyFin 5 (fun k => dodecNbr u k == v)

private def dodecMap : PlanarCubicMap where
  F := 12
  sides := fun _ => 5
  adj := dodecAdj
  nbr := dodecNbr
  sides_pos := fun _ => by omega
  adj_symm := by
    have h := allFin_eq_true (n := 12)
      (p := fun u => allFin 12 (fun v => dodecAdj u v == dodecAdj v u)) rfl
    intro u v
    exact eq_of_beq (allFin_eq_true (h u) v)
  adj_irrefl := by
    have h := allFin_eq_true (n := 12) (p := fun u => !dodecAdj u u) rfl
    intro u
    have hu := h u
    cases hc : dodecAdj u u
    · rfl
    · rw [hc] at hu; cases hu
  nbr_inj := by
    have h := allFin_eq_true (n := 12)
      (p := fun f => allFin 5 (fun a => allFin 5 (fun b => !(dodecNbr f a == dodecNbr f b) || (a == b)))) rfl
    intro f a b hab
    have hfab := allFin_eq_true (allFin_eq_true (h f) a) b
    simp [hab] at hfab
    exact hfab
  adj_iff := by
    intro u v
    dsimp [dodecAdj]
    rw [anyFin_eq_true_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, eq_of_beq hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; exact beq_self_eq_true _⟩
  trivalent_cycle := by
    have h := allFin_eq_true (n := 12)
      (p := fun f => allFin 5 (fun k =>
        dodecAdj (dodecNbr f k) (dodecNbr f ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩))) rfl
    intro f k
    exact allFin_eq_true (h f) k
  euler := rfl

private theorem cube_witness :
    ∃ M : PlanarCubicMap, M.F = 6 ∧ ∀ f : Fin M.F, M.sides f = 4 :=
  ⟨cubeMap, rfl, fun _ => rfl⟩

private theorem dodec_witness :
    ∃ M : PlanarCubicMap,
      M.F = 12 ∧ noSmallFaces M ∧ finCount M.F (isPentagon M) = 12 ∧
      ∀ u v : Fin M.F, M.adj u v = true → ¬ (M.sides u = 5 ∧ M.sides v = 6) := by
  refine ⟨dodecMap, rfl, fun _ => Nat.le_refl 5, rfl, ?_⟩
  intro u v _ ⟨_, hv6⟩
  change (5 : Nat) = 6 at hv6
  omega

end OMA.P_mo_180600

open OMA.S_mo_180600 OMA.P_mo_180600 in
theorem OMA.solution : type_of% @OMA.S_mo_180600.main :=
  ⟨euler_small_face, twelve_pentagons, cycle_indep_bound, wernicke_discharging,
   cube_witness, dodec_witness⟩
