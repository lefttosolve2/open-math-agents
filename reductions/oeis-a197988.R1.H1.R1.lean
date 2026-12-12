import OMAReductions.R_oeis_a197988_R1

-- Reduction oeis-a197988.R1.H1.R1 of step oeis-a197988.R1.H1
-- Credit: @dywsy21

/-!
Count incidences with a rim pentagon. Subdivision at an incidence leaves
a four-sided patch. It suffices to peel two families of four-sided words,
and the one-pentagon criterion determines the whole contribution of each
rim. A patch with j rim positions contributes 6 / j at each position.

The marking and subdivision constructions are due to @GusEllerm.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
For the one-pentagon rule and the layer operations see also
https://github.com/GusEllerm/open-math-agents/blob/nanocones-verified-proofs/proofs/oeis-a197988.lean
and @Mapika's account of the strip method of Brinkmann, Van Cleemput,
Graves and McLoud-Mann at
https://github.com/Mapika/open-math-agents/blob/e7c1ac894f93590970977ef5fb1615cc351afaf7/research/three-pentagon-nanocones/exact.md

K s consists of rooted, oriented patches with ordered side lengths s,
without requiring a pentagon on the rim. The slots in R are numbered
from zero, starting with the root and continuing at successive vertices
of degree three, omitting the last one which returns to the root face.
-/
namespace OMA.R_oeis_a197988_R1_H1_R1
open OMA.S_oeis_a197988 MulAction PowerSeries
open scoped Pointwise

/-- Passing from cosets of the corner group to rooted, oriented patches. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
def H1 : Prop :=
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let K (s : List ℕ) := Quot fun P Q : {M : MapData //
    let t := M.turn.SameCycle
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ t d (M.flip d)) ∧
    (∀ d e, t d e → t (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ t v d → ¬ t v e → Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → t d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, t d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    boundaryWord M M.root = (s.map side).flatten} =>
      let M := P.val
      let N := Q.val
      ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
        (∀ d, h (M.turn d) = N.turn (h d)) ∧ h M.root = N.root
  ∀ n, 0 < n → Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 3)) ⧸ symm n c) (1 : Equiv.Perm (Fin 3))) =
    Nat.card {x : K [n,n,n] // let M := x.out.val
      ∃ d ∈ outside M, (orbit (face M) (M.flip d)).card = 5}

/-- Rim positions detect rim pentagons. Rotations and reflection transport
a chosen incidence, and subdivision at it removes just that position. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
def H2 : Prop :=
  let K (s : List ℕ) := Quot fun P Q : {M : MapData //
    let t := M.turn.SameCycle
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ t d (M.flip d)) ∧
    (∀ d e, t d e → t (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ t v d → ¬ t v e → Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → t d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, t d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    boundaryWord M M.root = (s.map side).flatten} =>
      let M := P.val
      let N := Q.val
      ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
        (∀ d, h (M.turn d) = N.turn (h d)) ∧ h M.root = N.root
  let R (s : List ℕ) (x : K s) :=
    let M := x.out.val
    let L := boundaryWord M M.root
    let J := 0 :: (List.range L.length).filter fun i => L[i]? = some 3
    (Finset.range s.sum).filter fun p =>
      (orbit (face M) (M.flip ((face M ^ (J[p]?.getD 0)) M.root))).card = 5
  (∀ n : ℕ, 0 < n → ∀ x : K [n,n,n], (R [n,n,n] x).Nonempty ↔
    ∃ d ∈ outside x.out.val, (orbit (face x.out.val) (x.out.val.flip d)).card = 5) ∧
  (∀ n k i : ℕ, k < n → i < 3 →
    let s := [n,n,n]
    ∃ e : {x : K s // i*n+k ∈ R s x} ≃ {x : K s // min k (n-k) ∈ R s x},
      ∀ x, (R s (e x).1).card = (R s x.1).card) ∧
  ∀ u v : List ℕ, ∀ a b : ℕ, 0 < b → 2 ≤ u.length + v.length → u.length + v.length ≤ 3 →
    let s := u ++ (a+b) :: v
    let t := u ++ a :: b :: v
    let p := u.sum + a
    ∃ e : {x : K s // p ∈ R s x} ≃ {y : K t // p ∉ R t y},
      ∀ x, R s x.1 = insert p (R t (e x).1)

/-- The one-pentagon filling criterion, including the slot of its pentagon
when it touches the boundary. Equalities are read in cyclic order. -/
-- Source: https://github.com/GusEllerm/open-math-agents/blob/nanocones-verified-proofs/proofs/oeis-a197988.lean
def H3 : Prop :=
  let K (s : List ℕ) := Quot fun P Q : {M : MapData //
    let t := M.turn.SameCycle
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ t d (M.flip d)) ∧
    (∀ d e, t d e → t (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ t v d → ¬ t v e → Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → t d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, t d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    boundaryWord M M.root = (s.map side).flatten} =>
      let M := P.val
      let N := Q.val
      ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
        (∀ d, h (M.turn d) = N.turn (h d)) ∧ h M.root = N.root
  let R (s : List ℕ) (x : K s) :=
    let M := x.out.val
    let L := boundaryWord M M.root
    let J := 0 :: (List.range L.length).filter fun i => L[i]? = some 3
    (Finset.range s.sum).filter fun p =>
      (orbit (face M) (M.flip ((face M ^ (J[p]?.getD 0)) M.root))).card = 5
  ∀ a b c d e : ℕ, 0 < a+b+c+d+e →
    let s := [a,b,c,d,e]
    let m := a+b+c+d+e
    Subsingleton (K s) ∧
    (Nonempty (K s) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c) ∧
    ∀ x : K s, R s x =
      if a = c+d then {(b+c-e) % m}
      else if b = d+e then {(a+(c+d-a)) % m}
      else if c = e+a then {(a+b+(d+e-b)) % m}
      else if d = a+b then {(a+b+c+(e+a-c)) % m}
      else if e = b+c then {(a+b+c+d+(a+b-d)) % m}
      else ∅

/-- Remove a hexagonal layer. Only the positive case and a single zero
side are needed. With a zero side the two neighboring sides lose two. -/
-- Source: https://github.com/GusEllerm/open-math-agents/blob/nanocones-verified-proofs/proofs/oeis-a197988.lean
def H4 : Prop :=
  let K (s : List ℕ) := Quot fun P Q : {M : MapData //
    let t := M.turn.SameCycle
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ t d (M.flip d)) ∧
    (∀ d e, t d e → t (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ t v d → ¬ t v e → Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → t d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, t d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    boundaryWord M M.root = (s.map side).flatten} =>
      let M := P.val
      let N := Q.val
      ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
        (∀ d, h (M.turn d) = N.turn (h d)) ∧ h M.root = N.root
  let R (s : List ℕ) (x : K s) :=
    let M := x.out.val
    let L := boundaryWord M M.root
    let J := 0 :: (List.range L.length).filter fun i => L[i]? = some 3
    (Finset.range s.sum).filter fun p =>
      (orbit (face M) (M.flip ((face M ^ (J[p]?.getD 0)) M.root))).card = 5
  let Z (s : List ℕ) := {x : K s // R s x = ∅}
  (∀ a b h : ℕ, 0 < a → a ≤ b →
    Nonempty (Z [a,b,a+b+h,a+b+h] ≃ K [a-1,b-1,a+b+h-1,a+b+h-1])) ∧
  (∀ b h r : ℕ, 2 ≤ b →
    Nonempty (Z [0,b,b+h+r,b+h] ≃ K [0,b-2,b+h+r-1,b+h-2])) ∧
  (∀ b h r : ℕ, b < 2 → IsEmpty (Z [0,b,b+h+r,b+h]))

/-! The two elementary sums needed for the enumeration. -/

lemma third_step (m : ℕ) :
    (m+4)*(m+5)/6 = m+3 + (m+1)*(m+2)/6 := by
  rw [show (m+4)*(m+5) = (m+1)*(m+2) + 6*(m+3) by ring]
  omega

lemma slot_sum_step (n : ℕ) :
    let m (k : ℕ) := (2*k^3+1)/3
    let t (k : ℕ) := (k+1)*(k+2)/6
    2*m (n+2) + (n+2)*(3*(n+2)+1) =
      2*m n + n*(3*n+1) + 6*((n+1)*(n+2) + t (n+2) + t n) := by
  dsimp only
  obtain ⟨u,v,hv,rfl⟩ : ∃ u v : ℕ, v < 6 ∧ n = 6*u+v :=
    ⟨n/6,n%6,Nat.mod_lt _ (by decide), by omega⟩
  interval_cases v <;> ring_nf <;> omega

/-- Summing over all offsets of a side. Passing from n to n+2 and
shifting an interior offset by one preserves the difference of the two
pieces and adds n+2 to its contribution. -/
lemma slot_sum (n : ℕ) :
    let F (m k : ℕ) :=
      let a := min k (m-k)
      let b := max k (m-k)
      a*(b+1) + (b-a+1)*(b-a+2)/6
    6 * (∑ k ∈ Finset.range n, F n k) = 2*((2*n^3+1)/3) + n*(3*n+1) := by
  intro F
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [F]
  | more n ih _ =>
    have hs (k : ℕ) (hk : k ∈ Finset.range n) : F (n+2) (k+1) = F n k + (n+2) := by
      have hkn := Finset.mem_range.mp hk
      let a := min k (n-k)
      let b := max k (n-k)
      have ha : min (k+1) (n+2-(k+1)) = a+1 := by unfold a; omega
      have hb : max (k+1) (n+2-(k+1)) = b+1 := by unfold b; omega
      have hab : a+b = n := by unfold a b; omega
      dsimp only [F]
      rw [ha,hb,Nat.add_sub_add_right]
      change (a+1)*(b+1+1) + _ = a*(b+1) + _ + (n+2)
      nlinarith
    have h₀ : F (n+2) 0 = (n+3)*(n+4)/6 := by simp [F]
    have h₁ : F (n+2) (n+1) = n+2 + (n+1)*(n+2)/6 := by
      dsimp only [F]
      rw [show min (n+1) (n+2-(n+1)) = 1 by omega,
          show max (n+1) (n+2-(n+1)) = n+1 by omega, one_mul, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', h₁,h₀, Finset.sum_congr rfl hs,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have step := slot_sum_step n
    dsimp only at step
    rw [step, ← ih]
    ring

lemma cubic_shift (n : ℕ) :
    (2*(n+3)^3+1)/3 = (2*n^3+1)/3 + 6*n^2 + 18*n + 18 := by
  rw [show 2*(n+3)^3+1 = 2*n^3+1 + 3*(6*n^2+18*n+18) by ring]
  omega

lemma cubic_series :
    (PowerSeries.mk fun n : ℕ => if n = 0 then 0 else (((2*n^3+1)/3 : ℕ) : ℚ)) *
      ((1-X)^4*(1+X+X^2)) = X*(X^4+2*X^3+6*X^2+2*X+1) := by
  let m (n : ℕ) := (2*n^3+1)/3
  let S : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (m n : ℚ)
  have c (j : ℕ) : coeff j S = (m j : ℚ) := by
    simp only [S, coeff_mk]
    split
    · subst j; norm_num [m]
    · rfl
  have cx (j : ℕ) : coeff j (S*X) = if 1 ≤ j then coeff (j-1) S else 0 := by
    simpa using coeff_mul_X_pow' S 1 j
  have recm (n : ℕ) :
      m (n+6)+3*m (n+4)+3*m (n+2)+m n =
      3*m (n+5)+2*m (n+3)+3*m (n+1) := by
    dsimp only [m]
    rw [cubic_shift (n+3), cubic_shift (n+2), cubic_shift (n+1), cubic_shift n]
    ring
  change S * _ = _
  rw [show S * ((1-X)^4*(1+X+X^2)) =
        S - (3:ℕ) • (S*X) + (3:ℕ) • (S*X^2) - (2:ℕ) • (S*X^3) +
          (3:ℕ) • (S*X^4) - (3:ℕ) • (S*X^5) + S*X^6 by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring,
      show (X:PowerSeries ℚ)*(X^4+2*X^3+6*X^2+2*X+1) =
        X^5 + (2:ℕ) • X^4 + (6:ℕ) • X^3 + (2:ℕ) • X^2 + X by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring]
  ext j
  simp only [map_add, map_sub, map_nsmul, cx,
    coeff_mul_X_pow', coeff_X_pow, coeff_X, c]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hj : j < 6
  · interval_cases j <;> norm_num [m]
  · obtain ⟨n,rfl⟩ : ∃ n, j = n+6 := ⟨j-6,by omega⟩
    have h : (m (n+6):ℚ)+3*m (n+4)+3*m (n+2)+m n =
        3*m (n+5)+2*m (n+3)+3*m (n+1) := by exact_mod_cast recm n
    simp only [if_pos (show 1 ≤ n+6 by omega), if_pos (show 2 ≤ n+6 by omega),
      if_pos (show 3 ≤ n+6 by omega), if_pos (show 4 ≤ n+6 by omega),
      if_pos (show 5 ≤ n+6 by omega), if_pos (show 6 ≤ n+6 by omega),
      if_neg (show n+6 ≠ 1 by omega), if_neg (show n+6 ≠ 2 by omega),
      if_neg (show n+6 ≠ 3 by omega), if_neg (show n+6 ≠ 4 by omega),
      if_neg (show n+6 ≠ 5 by omega)]
    change (m (n+6):ℚ) - 3 * m (n+5) + 3 * m (n+4) - 2 * m (n+3) +
      3 * m (n+2) - 3 * m (n+1) + m n = _
    linarith

/-! Subdivision in a four-sided patch. The two endpoints of the
admissible interval give the same patch. Every interior point gives
a different patch with only one pentagon on the rim. -/

lemma slot_transfer {A B : Type} (F : A → Finset ℕ) (G : B → Finset ℕ)
    (p l u : ℕ) {V : Prop} {Y : Finset ℕ}
    (sub : ∃ e : {x // p ∈ F x} ≃ {y // p ∉ G y},
      ∀ x, F x.1 = insert p (G (e x).1))
    (pent : Subsingleton B ∧ (Nonempty B ↔ V) ∧ ∀ y, G y = Y)
    (hv : V ↔ l ≤ p ∧ p ≤ u)
    (hy : V → Y = if p = l then {u} else if p = u then {l} else ∅) :
    ((∃ x, p ∈ F x) ↔ l < u ∧ l ≤ p ∧ p ≤ u) ∧
    (∀ x y, p ∈ F x → p ∈ F y → x = y) ∧
    ∀ x, p ∈ F x → F x = insert p (if p = l then {u} else if p = u then {l} else ∅) := by
  obtain ⟨e, he⟩ := sub
  obtain ⟨hB, hV, hG⟩ := pent
  have hiff : (∃ x, p ∈ F x) ↔ V ∧ p ∉ Y := by
    constructor
    · rintro ⟨x,hx⟩
      let y := e ⟨x,hx⟩
      exact ⟨hV.mp ⟨y.1⟩, hG y.1 ▸ y.2⟩
    · rintro ⟨h,hn⟩
      obtain ⟨y⟩ := hV.mpr h
      let x := e.symm ⟨y,by rwa [hG]⟩
      exact ⟨x.1,x.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hiff]
    by_cases v : V
    · rw [hy v,hv]
      split_ifs <;> simp <;> omega
    · rw [hv] at v
      rw [hv]
      tauto
  · intro x y hx hy'
    exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨x,hx⟩) (e ⟨y,hy'⟩)))
  · intro x hx
    exact (he ⟨x,hx⟩).trans (by rw [hG,hy (hiff.mp ⟨x,hx⟩).1])

section Geometry
variable {K : List ℕ → Type} (R : ∀ s, K s → Finset ℕ)

set_option maxHeartbeats 1200000 in
/-- For sides a,b,c,d with c = a+b+h+r and d = a+b+h, only the
last two sides can contain rim pentagons. The interval of offsets
starts at a+c and ends at 2a+b+d. -/
lemma quad_slots
    (bd : ∀ s x p, p ∈ R s x → p < s.sum)
    (hp : ∀ u v : List ℕ, ∀ a b : ℕ, 0 < b → 2 ≤ u.length + v.length → u.length + v.length ≤ 3 →
      let s := u ++ (a+b) :: v
      let t := u ++ a :: b :: v
      let p := u.sum + a
      ∃ e : {x : K s // p ∈ R s x} ≃ {y : K t // p ∉ R t y},
        ∀ x, R s x.1 = insert p (R t (e x).1))
    (ht : ∀ a b c d e : ℕ, 0 < a+b+c+d+e →
      let s := [a,b,c,d,e]
      let m := a+b+c+d+e
      Subsingleton (K s) ∧
      (Nonempty (K s) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c) ∧
      ∀ x : K s, R s x =
        if a = c+d then {(b+c-e) % m}
        else if b = d+e then {(a+(c+d-a)) % m}
        else if c = e+a then {(a+b+(d+e-b)) % m}
        else if d = a+b then {(a+b+c+(e+a-c)) % m}
        else if e = b+c then {(a+b+c+d+(a+b-d)) % m}
        else ∅)
    (a b h r : ℕ) (hab : a ≤ b) (hr : a = 0 ∨ r = 0) (p : ℕ) :
    let c := a+b+h+r
    let d := a+b+h
    let s := [a,b,c,d]
    let l := a+c
    let u := 2*a+b+d
    ((∃ x, p ∈ R s x) ↔ l < u ∧ l ≤ p ∧ p ≤ u) ∧
    (∀ x y, p ∈ R s x → p ∈ R s y → x = y) ∧
    ∀ x, p ∈ R s x → R s x = insert p (if p = l then {u} else if p = u then {l} else ∅) := by
  intro c d s l u
  by_cases h₀ : p < a
  · have e := hp [] [b,c,d] p (a-p) (by omega) (by simp) (by simp)
    dsimp only [List.nil_append, List.sum_nil] at e
    rw [Nat.add_sub_of_le h₀.le, zero_add] at e
    refine slot_transfer _ _ _ _ _ e (ht p (a-p) b c d (by omega)) ?_ ?_
    · omega
    · intro v; omega
  by_cases h₁ : p < a+b
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h₀)
    have hz : z ≤ b := by omega
    have e := hp [a] [c,d] z (b-z) (by omega) (by simp) (by simp)
    dsimp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil] at e
    rw [Nat.add_sub_of_le hz, add_zero] at e
    refine slot_transfer _ _ _ _ _ e (ht a z (b-z) c d (by omega)) ?_ ?_
    · omega
    · intro v; omega
  by_cases h₂ : p < a+b+c
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h₁)
    have hz : z ≤ c := by omega
    have e := hp [a,b] [d] z (c-z) (by omega) (by simp) (by simp)
    dsimp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil] at e
    rw [Nat.add_sub_of_le hz, add_zero] at e
    refine slot_transfer _ _ _ _ _ e (ht a b z (c-z) d (by omega)) ?_ ?_
    · omega
    · intro v
      rw [if_neg (by omega : a ≠ z+(c-z)), if_neg (by omega : b ≠ c-z+d)]
      split_ifs <;> first | rfl | omega | (rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega)
  by_cases h₃ : p < a+b+c+d
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h₂)
    have hz : z ≤ d := by omega
    have e := hp [a,b,c] [] z (d-z) (by omega) (by simp) (by simp)
    dsimp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil] at e
    rw [Nat.add_sub_of_le hz, add_zero, ← add_assoc a] at e
    refine slot_transfer _ _ _ _ _ e (ht a b c z (d-z) (by omega)) ?_ ?_
    · omega
    · intro v
      rw [if_neg (by omega : a ≠ c+z)]
      split_ifs <;> first | rfl | omega | (rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega)
  have bad (x : K s) (hx : p ∈ R s x) : False := by
    have hlt := bd s x p hx
    simp only [s, List.sum_cons, List.sum_nil] at hlt
    omega
  exact ⟨⟨fun ⟨x,hx⟩ => (bad x hx).elim, by omega⟩, fun x _ hx => (bad x hx).elim,
    fun x hx => (bad x hx).elim⟩

end Geometry

/-- Count the admissible rim positions once each, omitting the upper
endpoint. Record also the unique patch that has two such positions. -/
lemma rim_interval {A : Type} (F : A → Finset ℕ) (l u : ℕ)
    (hs : ∀ p : ℕ,
      ((∃ x, p ∈ F x) ↔ l < u ∧ l ≤ p ∧ p ≤ u) ∧
      (∀ x y, p ∈ F x → p ∈ F y → x = y) ∧
      ∀ x, p ∈ F x → F x = insert p (if p = l then {u} else if p = u then {l} else ∅)) :
    Finite {x // (F x).Nonempty} ∧ Nat.card {x // (F x).Nonempty} = u-l ∧
    (∀ x, (F x).card ≤ 2) ∧
    (l < u → Nat.card {x // (F x).card = 2} = 1) := by
  classical
  let B := {x // (F x).Nonempty}
  let I := ↥(Finset.Ico l u)
  have sel (x : B) : ∃ i : I, i.val ∈ F x.1 := by
    obtain ⟨p,hp⟩ := x.2
    obtain ⟨hlu,hl,hu⟩ := (hs p).1.mp ⟨x.1,hp⟩
    rcases hu.eq_or_lt with rfl | hlt
    · refine ⟨⟨l, Finset.mem_Ico.mpr ⟨le_rfl,hlu⟩⟩, ?_⟩
      rw [(hs p).2.2 _ hp]
      simp [hlu.ne']
    · exact ⟨⟨p,Finset.mem_Ico.mpr ⟨hl,hlt⟩⟩,hp⟩
  choose f hf using sel
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext ((hs (f x).val).2.1 _ _ (hf x) (eq.symm ▸ hf y))
    · intro i
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp i.2
      obtain ⟨x,hx⟩ := (hs i.val).1.mpr ⟨hl.trans_lt hu,hl,hu.le⟩
      let y : B := ⟨x,i.val,hx⟩
      refine ⟨y, ?_⟩
      have hmem : (f y).val ∈ F x := hf y
      have hlt := (Finset.mem_Ico.mp (f y).2).2
      rw [(hs i.val).2.2 x hx, if_neg hu.ne] at hmem
      split at hmem <;> simp [hlt.ne] at hmem <;> exact hmem
  let e : B ≃ I := Equiv.ofBijective f bij
  have hw (x : A) (p : ℕ) (hp : p ∈ F x) :
      (F x).card ≤ 2 ∧ ((F x).card = 2 → l ∈ F x) := by
    have hlu := ((hs p).1.mp ⟨x,hp⟩).1
    rw [(hs p).2.2 _ hp]
    split_ifs with h₁ h₂
    · subst p; simp [hlu.ne]
    · subst p; simp [hlu.ne']
    · simp
  refine ⟨Finite.of_equiv I e.symm, ?_, ?_, ?_⟩
  · exact (Nat.card_congr e).trans (by unfold I; rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico])
  · intro x
    rcases (F x).eq_empty_or_nonempty with h|⟨p,hp⟩
    · simp [h]
    · exact (hw x p hp).1
  · intro hlu
    have mem (x : {x // (F x).card = 2}) : l ∈ F x.1 := by
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (F x.val).card by rw [x.2]; decide)
      exact (hw _ p hp).2 x.2
    have : Subsingleton {x // (F x).card = 2} :=
      ⟨fun x y => Subtype.ext ((hs l).2.1 _ _ (mem x) (mem y))⟩
    obtain ⟨x,hx⟩ := (hs l).1.mpr ⟨hlu,le_rfl,hlu.le⟩
    have : Nonempty {x // (F x).card = 2} :=
      ⟨⟨x, by rw [(hs l).2.2 _ hx]; simp [hlu.ne]⟩⟩
    exact Nat.card_unique

lemma total_from_parts {A : Type} (F : A → Finset ℕ) (m n : ℕ)
    (h₁ : Finite {x // (F x).Nonempty} ∧ Nat.card {x // (F x).Nonempty} = m)
    (h₀ : Finite {x // F x = ∅} ∧ Nat.card {x // F x = ∅} = n) :
    Finite A ∧ Nat.card A = m+n := by
  classical
  let e : {x // (F x).Nonempty} ⊕ {x // F x = ∅} ≃ A :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ =>
      Finset.not_nonempty_iff_eq_empty.symm)).trans (Equiv.sumCompl _)
  have := h₁.1
  have := h₀.1
  exact ⟨Finite.of_equiv _ e, by rw [← Nat.card_congr e, Nat.card_sum,h₁.2,h₀.2]⟩

/-! Removing the layers with no pentagon. -/

lemma third_step_all (b r : ℕ) :
    (b-r+1)*(b-r+2)/6 = b-r + (b-2-(r+1)+1)*(b-2-(r+1)+2)/6 := by
  rw [show b-2-(r+1) = b-r-3 by omega]
  generalize b-r = k
  by_cases hk : k < 3
  · interval_cases k <;> decide
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+3 := ⟨k-3, by omega⟩
    rw [Nat.add_sub_cancel]
    exact third_step n

lemma carry_count {A B : Type} (e : A ≃ B) (n : ℕ)
    (h : Finite B ∧ Nat.card B = n) : Finite A ∧ Nat.card A = n := by
  have := h.1
  exact ⟨Finite.of_equiv B e.symm, (Nat.card_congr e).trans h.2⟩

/-- A layer with all sides positive removes one unit at each end of
the split side. From the first zero on, the rim counts fall by three. -/
lemma quad_count {K : List ℕ → Type} (R : ∀ s, K s → Finset ℕ)
    (rim : ∀ a b h r : ℕ, a ≤ b → (a = 0 ∨ r = 0) →
      let s := [a,b,a+b+h+r,a+b+h]
      Finite {x // (R s x).Nonempty} ∧ Nat.card {x // (R s x).Nonempty} = a+b-r)
    (he : let Z (s : List ℕ) := {x : K s // R s x = ∅}
    (∀ a b h : ℕ, 0 < a → a ≤ b →
      Nonempty (Z [a,b,a+b+h,a+b+h] ≃ K [a-1,b-1,a+b+h-1,a+b+h-1])) ∧
    (∀ b h r : ℕ, 2 ≤ b →
      Nonempty (Z [0,b,b+h+r,b+h] ≃ K [0,b-2,b+h+r-1,b+h-2])) ∧
    (∀ b h r : ℕ, b < 2 → IsEmpty (Z [0,b,b+h+r,b+h])))
    (a b h : ℕ) (hab : a ≤ b) :
    let s := [a,b,a+b+h,a+b+h]
    Finite (K s) ∧ Nat.card (K s) = a*(b+1) + (b-a+1)*(b-a+2)/6 := by
  dsimp only at he
  have edge (b h r : ℕ) :
      let s := [0,b,b+h+r,b+h]
      Finite (K s) ∧ Nat.card (K s) = (b-r+1)*(b-r+2)/6 := by
    induction b using Nat.strong_induction_on generalizing h r with
    | h b ih =>
      have hr := rim 0 b h r (by omega) (Or.inl rfl)
      dsimp only at hr
      rw [zero_add] at hr
      dsimp only
      rw [third_step_all]
      apply total_from_parts (R [0,b,b+h+r,b+h]) _ _ hr
      by_cases hb : 2 ≤ b
      · obtain ⟨e⟩ := he.2.1 b h r hb
        apply carry_count e
        have hi := ih (b-2) (by omega) h (r+1)
        dsimp only at hi
        rw [show b-2+h+(r+1) = b+h+r-1 by omega,
          show b-2+h = b+h-2 by omega] at hi
        exact hi
      · have hempty := he.2.2 b h r (by omega)
        rw [show b-2-(r+1) = 0 by omega]
        exact ⟨inferInstance,by rw [Nat.card_of_isEmpty]⟩
  induction a generalizing b h with
  | zero =>
    simpa only [zero_add,zero_mul,Nat.sub_zero,add_zero] using edge b h 0
  | succ a ih =>
    obtain ⟨b,rfl⟩ : ∃ b', b = b'+1 := ⟨b-1,by omega⟩
    have hr := rim (a+1) (b+1) h 0 hab (Or.inr rfl)
    simp only [Nat.sub_zero] at hr
    obtain ⟨e⟩ := he.1 (a+1) (b+1) h (by omega) hab
    have hi := ih b (h+1) (by omega)
    dsimp only at hi ⊢
    rw [show a+b+(h+1) = a+1+(b+1)+h-1 by omega] at hi
    have hz := carry_count e _ hi
    rw [Nat.add_sub_add_right, show (a+1)*(b+1+1)+(b-a+1)*(b-a+2)/6 =
        a+1+(b+1)+(a*(b+1)+(b-a+1)*(b-a+2)/6) by ring]
    exact total_from_parts _ _ _ hr hz

/-! Double count the marked patches with a chosen rim position. -/

/-- After subdivision a patch has zero, one or two remaining rim
pentagons. Its weight at the chosen position is respectively 6, 3 or 2. -/
lemma incidence_weight {A B : Type} (f : A → ℕ) (G : B → Finset ℕ)
    (e : A ≃ B) (hf : ∀ x, f x = (G (e x)).card + 1)
    (n t : ℕ) (ht : Finite B ∧ Nat.card B = t)
    (hr : Nat.card {y // (G y).Nonempty} = n)
    (hb : ∀ y, (G y).card ≤ 2) (hd : Nat.card {y // (G y).card = 2} = 1) :
    Finite A ∧ (∀ x, f x ≤ 3) ∧
    Nat.card (Σ x, Fin (6 / f x)) + (3*n+1) = 6*t := by
  classical
  have := ht.1
  have ha := Finite.of_equiv B e.symm
  refine ⟨ha, fun x => by rw [hf]; have := hb (e x); omega, ?_⟩
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_sigma, ← ht.2]
  simp only [Nat.card_fin]
  rw [Fintype.sum_equiv e (fun x => 6 / f x) (fun y => 6 / ((G y).card+1))
        (fun x => by rw [hf])]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] at hr hd
  conv_lhs => rhs; rw [← hd, ← hr]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have ones (y : B) :
      6 / ((G y).card+1) +
        (3 * (if (G y).Nonempty then 1 else 0) + (if (G y).card = 2 then 1 else 0)) = 6 := by
    have bound := hb y
    simp only [← Finset.card_pos]
    interval_cases (G y).card <;> decide
  rw [Finset.sum_congr rfl (fun y _ => ones y), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

lemma sum_incidences {X : Type} (F : X → Finset ℕ) (N : ℕ)
    (bound : ∀ x p, p ∈ F x → p < N)
    (finite : ∀ p < N, Finite {x // p ∈ F x})
    (small : ∀ p < N, ∀ x : {x // p ∈ F x}, (F x.1).card ≤ 3) :
    (∑ p ∈ Finset.range N, Nat.card (Σ x : {x // p ∈ F x}, Fin (6 / (F x.1).card))) =
      Nat.card {x // (F x).Nonempty} * 6 := by
  classical
  let T := {x // (F x).Nonempty}
  let A (p : ℕ) := {x // p ∈ F x}
  let I := Σ p : Fin N, A p.val
  let J := Σ x : T, ↥(F x.val)
  let e : I ≃ J :=
    { toFun := fun ⟨p,x⟩ => ⟨⟨x.val,p.val,x.2⟩,p.val,x.2⟩
      invFun := fun ⟨x,p⟩ => ⟨⟨p.val,bound _ _ p.2⟩,x.val,p.2⟩
      left_inv := fun ⟨_,_⟩ => rfl
      right_inv := fun ⟨_,_⟩ => rfl }
  let _ (p : Fin N) : Fintype (A p.val) := @Fintype.ofFinite _ (finite p.val p.isLt)
  have hT : Finite T := by
    apply Finite.of_surjective (fun z : I => (e z).1)
    intro x
    obtain ⟨p,hp⟩ := x.2
    exact ⟨e.symm ⟨x,p,hp⟩,rfl⟩
  let _ := Fintype.ofFinite T
  have h6 (x : T) : (F x.val).card * (6 / (F x.val).card) = 6 := by
    obtain ⟨p,hp⟩ := x.2
    have hlo : 0 < (F x.val).card := Finset.card_pos.mpr x.2
    have hhi : (F x.val).card ≤ 3 := small p (bound _ _ hp) ⟨x.val,hp⟩
    interval_cases (F x.val).card <;> decide
  rw [← Fin.sum_univ_eq_sum_range
    (fun p => Nat.card (Σ x : A p, Fin (6 / (F x.1).card))) N]
  calc
    _ = ∑ z : I, 6 / (F z.2.1).card := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Nat.card_sigma]
      simp only [Nat.card_fin]
    _ = ∑ z : J, 6 / (F z.1.1).card := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ _x : T, 6 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, h6]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact congrArg (· * 6) (Nat.card_eq_fintype_card (α := T)).symm

lemma three_sides (w t : ℕ → ℕ) (n C : ℕ)
    (hw : ∀ k < n, ∀ i < 3, w (i*n+k) + C = 6*t k) :
    (∑ p ∈ Finset.range (3*n), w p) + 3*n*C = 3*(6 * ∑ k ∈ Finset.range n, t k) := by
  have block (i : ℕ) (hi : i < 3) :
      (∑ k ∈ Finset.range n, w (i*n+k)) + n*C = 6 * ∑ k ∈ Finset.range n, t k := by
    have h := Finset.sum_congr (s₁ := Finset.range n) rfl
      (fun k hk => hw k (Finset.mem_range.mp hk) i hi)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum] at h
    exact h
  have h₀ := block 0 (by decide)
  have h₁ := block 1 (by decide)
  have h₂ := block 2 (by decide)
  simp only [zero_mul,zero_add] at h₀
  simp only [one_mul] at h₁
  rw [two_mul] at h₂
  rw [show 3*n = n+n+n by omega, Finset.sum_range_add, Finset.sum_range_add]
  nlinarith

lemma marked_count {X : Type} (F : X → Finset ℕ) (n : ℕ)
    (bound : ∀ x p, p ∈ F x → p < 3*n)
    (block : ∀ k < n, ∀ i < 3,
      let a := min k (n-k)
      let b := max k (n-k)
      let A := {x // i*n+k ∈ F x}
      Finite A ∧ (∀ x : A, (F x.val).card ≤ 3) ∧
      Nat.card (Σ x : A, Fin (6 / (F x.val).card)) + (3*n+1) =
        6*(a*(b+1) + (b-a+1)*(b-a+2)/6)) :
    Nat.card {x // (F x).Nonempty} = (2*n^3+1)/3 := by
  have split (p : ℕ) (hp : p < 3*n) : ∃ k < n, ∃ i < 3, i*n+k = p := by
    by_cases h : p < n
    · exact ⟨p,h,0,by decide,by simp⟩
    by_cases h' : p < 2*n
    · exact ⟨p-n,by omega,1,by decide,by omega⟩
    · exact ⟨p-2*n,by omega,2,by decide,by omega⟩
  have inc := sum_incidences F (3*n) bound
    (fun p hp => by
      obtain ⟨k,hk,i,hi,rfl⟩ := split p hp
      exact (block k hk i hi).1)
    (fun p hp => by
      obtain ⟨k,hk,i,hi,rfl⟩ := split p hp
      exact (block k hk i hi).2.1)
  let w (p : ℕ) := Nat.card (Σ x : {x // p ∈ F x}, Fin (6 / (F x.1).card))
  let t (k : ℕ) :=
    let a := min k (n-k)
    let b := max k (n-k)
    a*(b+1)+(b-a+1)*(b-a+2)/6
  have eq := three_sides w t n (3*n+1) (fun k hk i hi => (block k hk i hi).2.2)
  have slots : 6 * (∑ k ∈ Finset.range n, t k) = 2*((2*n^3+1)/3) + n*(3*n+1) := slot_sum n
  change (∑ p ∈ Finset.range (3*n), w p) = _ at inc
  rw [inc,slots] at eq
  nlinarith

set_option maxHeartbeats 800000 in
/-- All enumeration from the local geometric rules, for any family of
marked fillings with those rules. -/
lemma from_geometry {K : List ℕ → Type} (R : ∀ s, K s → Finset ℕ)
    (bd : ∀ s x p, p ∈ R s x → p < s.sum)
    (hq : ∀ n k i : ℕ, k < n → i < 3 →
      let s := [n,n,n]
      ∃ e : {x : K s // i*n+k ∈ R s x} ≃ {x : K s // min k (n-k) ∈ R s x},
        ∀ x, (R s (e x).1).card = (R s x.1).card)
    (hp : ∀ u v : List ℕ, ∀ a b : ℕ, 0 < b → 2 ≤ u.length + v.length → u.length + v.length ≤ 3 →
      let s := u ++ (a+b) :: v
      let t := u ++ a :: b :: v
      let p := u.sum + a
      ∃ e : {x : K s // p ∈ R s x} ≃ {y : K t // p ∉ R t y},
        ∀ x, R s x.1 = insert p (R t (e x).1))
    (ht : ∀ a b c d e : ℕ, 0 < a+b+c+d+e →
      let s := [a,b,c,d,e]
      let m := a+b+c+d+e
      Subsingleton (K s) ∧
      (Nonempty (K s) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c) ∧
      ∀ x : K s, R s x =
        if a = c+d then {(b+c-e) % m}
        else if b = d+e then {(a+(c+d-a)) % m}
        else if c = e+a then {(a+b+(d+e-b)) % m}
        else if d = a+b then {(a+b+c+(e+a-c)) % m}
        else if e = b+c then {(a+b+c+d+(a+b-d)) % m}
        else ∅)
    (he : let Z (s : List ℕ) := {x : K s // R s x = ∅}
    (∀ a b h : ℕ, 0 < a → a ≤ b →
      Nonempty (Z [a,b,a+b+h,a+b+h] ≃ K [a-1,b-1,a+b+h-1,a+b+h-1])) ∧
    (∀ b h r : ℕ, 2 ≤ b →
      Nonempty (Z [0,b,b+h+r,b+h] ≃ K [0,b-2,b+h+r-1,b+h-2])) ∧
    (∀ b h r : ℕ, b < 2 → IsEmpty (Z [0,b,b+h+r,b+h])))
    (n : ℕ) :
    Nat.card {x // (R [n,n,n] x).Nonempty} = (2*n^3+1)/3 := by
  have rim (a b h r : ℕ) (hab : a ≤ b) (hr : a = 0 ∨ r = 0) :
      let s := [a,b,a+b+h+r,a+b+h]
      Finite {x // (R s x).Nonempty} ∧ Nat.card {x // (R s x).Nonempty} = a+b-r := by
    have hh := rim_interval (R [a,b,a+b+h+r,a+b+h]) (a+(a+b+h+r)) (2*a+b+(a+b+h))
      (quad_slots R bd hp ht a b h r hab hr)
    exact ⟨hh.1,hh.2.1.trans (by omega)⟩
  apply marked_count (R [n,n,n]) n
  · intro x p h
    have hlt := bd _ x p h
    simp only [List.sum_cons,List.sum_nil] at hlt
    omega
  intro k hk i hi
  let a := min k (n-k)
  let b := max k (n-k)
  have hab : a ≤ b := by unfold a b; omega
  have hb : 0 < b := by unfold b; omega
  have hn : a+b = n := by unfold a b; omega
  let s := [a,b,n,n]
  have hs := quad_slots R bd hp ht a b 0 0 hab (Or.inr rfl)
  dsimp only at hs
  rw [hn] at hs
  have no (x : K s) : a ∉ R s x := by
    intro hx
    have := ((hs a).1.mp ⟨x,hx⟩).2.1
    omega
  have hw := rim_interval (R s) (a+n) (2*a+b+n) hs
  have htotal := quad_count R rim he a b 0 hab
  dsimp only at htotal
  rw [hn] at htotal
  have hprom := hp [] [n,n] a b hb (by simp) (by simp)
  dsimp only [List.nil_append,List.sum_nil] at hprom
  rw [zero_add,hn] at hprom
  obtain ⟨e,heq⟩ := hprom
  obtain ⟨rot,hrot⟩ := hq n k i hk hi
  let unmark : {x : K s // a ∉ R s x} ≃ K s := Equiv.subtypeUnivEquiv no
  refine incidence_weight (fun x : {x // i*n+k ∈ R [n,n,n] x} => (R [n,n,n] x.val).card)
    (R s) ((rot.trans e).trans unmark) ?_ n _ htotal (hw.2.1.trans (by omega))
      hw.2.2.1 (hw.2.2.2 (by omega))
  intro x
  rw [← hrot x,heq,Finset.card_insert_of_notMem (e (rot x)).2]
  rfl

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a197988_R1.H1 := by
  intro marking geometry pentagon layers
  let K (s : List ℕ) := Quot fun P Q : {M : MapData //
    let t := M.turn.SameCycle
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ t d (M.flip d)) ∧
    (∀ d e, t d e → t (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ t v d → ¬ t v e → Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → t d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, t d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    boundaryWord M M.root = (s.map side).flatten} =>
      let M := P.val
      let N := Q.val
      ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
        (∀ d, h (M.turn d) = N.turn (h d)) ∧ h M.root = N.root
  let R (s : List ℕ) (x : K s) :=
    let M := x.out.val
    let L := boundaryWord M M.root
    let J := 0 :: (List.range L.length).filter fun i => L[i]? = some 3
    (Finset.range s.sum).filter fun p =>
      (orbit (face M) (M.flip ((face M ^ (J[p]?.getD 0)) M.root))).card = 5
  have bound (s : List ℕ) (x : K s) (p : ℕ) (hp : p ∈ R s x) : p < s.sum :=
    Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  obtain ⟨rim, symmetries, subdivision⟩ := geometry
  refine ⟨fun n => (2*n^3+1)/3, ?_, cubic_series⟩
  intro n hn
  have he : Nat.card {x : K [n,n,n] // let M := x.out.val
        ∃ d ∈ outside M, (orbit (face M) (M.flip d)).card = 5} =
      Nat.card {x // (R [n,n,n] x).Nonempty} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => (rim n hn x).symm)
  have hcount := from_geometry R bound symmetries subdivision pentagon layers n
  have hp : 0 < n^3 := by positivity
  exact ⟨Nat.div_pos (by omega) (by decide), (marking n hn).trans (he.trans hcount)⟩

end OMA.R_oeis_a197988_R1_H1_R1
