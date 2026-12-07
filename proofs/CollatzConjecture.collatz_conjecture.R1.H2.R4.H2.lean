import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R4

open CollatzConjecture

namespace CollatzPeak

private theorem previous {S : ℕ → Prop} (pre : ∀ x, S x → ∃ y, S y ∧ collatzStep y=x)
    {x : ℕ} (hx : S x) : S (2*x) ∨ ∃ y, S y ∧ Odd y ∧ 3*y+1=x := by
  obtain ⟨y,hy,hs⟩ := pre x hx
  unfold collatzStep at hs
  split_ifs at hs with he
  · obtain ⟨d,hd⟩ := he
    have : y=2*x := by omega
    exact Or.inl (this ▸ hy)
  · exact Or.inr ⟨y,hy,Nat.not_even_iff_odd.mp he,hs⟩

private theorem no_three {S : ℕ → Prop} {B : ℕ} (bound : ∀ x, S x → 0<x ∧ x≤B)
    (pre : ∀ x, S x → ∃ y, S y ∧ collatzStep y=x) {x : ℕ} (hx : S x) : x%3≠0 := by
  intro h3
  have aux (d : ℕ) : ∀ y, B-y=d → S y → y%3=0 → False := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro y hd hy hm
      rcases previous pre hy with hh | ⟨z,_,_,hz⟩
      · obtain ⟨hp, _⟩ := bound y hy
        obtain ⟨_, hle⟩ := bound _ hh
        exact ih (B-2*y) (by omega) (2*y) rfl hh (by omega)
      · omega
  exact aux _ x rfl hx h3

/-- Two successive odd predecessors of the largest odd cycle point leave four residues modulo 27. -/
theorem inverse {S : ℕ → Prop} {u : ℕ} (hu : 1<u) (ho : Odd u) (hs : S u)
    (bound : ∀ x, S x → 0<x ∧ x≤3*u+1) (pre : ∀ x, S x → ∃ y, S y ∧ collatzStep y=x) :
    u%27=2 ∨ u%27=17 ∨ u%27=20 ∨ u%27=26 := by
  have double_odd {x : ℕ} (hx : S x) (hh : Odd x) : S (2*x) := by
    rcases previous pre hx with h | ⟨y,_,hy,he⟩
    · exact h
    · obtain ⟨i,hi⟩ := hy
      obtain ⟨j,hj⟩ := hh
      omega
  obtain h | ⟨v,hv,hov,he⟩ := previous pre (double_odd hs ho)
  · have := (bound _ h).2
    omega
  rcases previous pre (double_odd hv hov) with h | ⟨w,hw,_,hwv⟩
  · rcases previous pre h with hh | ⟨w,hw,_,hwv⟩
    · have := (bound _ hh).2
      omega
    · have := no_three bound pre hw
      omega
  · have := no_three bound pre hw
    omega

/-- A third odd predecessor reduces the candidates to six residues modulo 81. -/
theorem inverse81 {S : ℕ → Prop} {u : ℕ} (hu : 1<u) (ho : Odd u) (hs : S u)
    (bound : ∀ x, S x → 0<x ∧ x≤3*u+1) (pre : ∀ x, S x → ∃ y, S y ∧ collatzStep y=x) :
    u%81=20 ∨ u%81=26 ∨ u%81=44 ∨ u%81=71 ∨ u%81=74 ∨ u%81=80 := by
  have h27 := inverse hu ho hs bound pre
  have large : 16 < u := by obtain ⟨j,hj⟩ := ho; omega
  have dbl {x : ℕ} (hx : S x) (hh : Odd x) : S (2*x) := by
    rcases previous pre hx with h | ⟨z,_,hz,he⟩
    · exact h
    · obtain ⟨i,hi⟩ := hz
      obtain ⟨j,hj⟩ := hh
      omega
  have two {x : ℕ} (hx : S x) (hh : Odd x) (big : 3*u+1 < 4*x) :
      ∃ z, S z ∧ Odd z ∧ 3*z+1=2*x := by
    rcases previous pre (dbl hx hh) with h | h
    · have := (bound _ h).2
      omega
    · exact h
  have four {x : ℕ} (hx : S x) (hh : Odd x) (big : 3*u+1 < 8*x) :
      ∃ z, S z ∧ Odd z ∧ (3*z+1=2*x ∨ 3*z+1=4*x) := by
    rcases previous pre (dbl hx hh) with h | ⟨z,hz,ho',he⟩
    · rcases previous pre h with h' | ⟨z,hz,ho',he⟩
      · have := (bound _ h').2
        omega
      · exact ⟨z,hz,ho',Or.inr (by omega)⟩
    · exact ⟨z,hz,ho',Or.inl he⟩
  obtain ⟨v,hv,ov,ev⟩ := two hs ho (by omega)
  obtain ⟨w,hw,ow,ew|ew⟩ := four hv ov (by omega)
  · obtain ⟨z,hz,_,ez|ez⟩ := four hw ow (by omega) <;>
      have := no_three bound pre hz <;> omega
  · obtain ⟨z,hz,_,ez⟩ := two hw ow (by omega)
    have := no_three bound pre hz
    omega

end CollatzPeak

/-! # Forward residue sieve for a Collatz orbit bounded by its first odd step -/

open CollatzConjecture

namespace CollatzPeak

-- The current iterate is `a * q + b`, and the proposed bound is `capA * q + capB`.
-- An even coefficient makes the parity independent of the quotient `q`.
private def escapes (capA capB : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
      if capA ≤ a ∧ capB < b then true
      else if a % 2 = 0 then
        if b % 2 = 0 then escapes capA capB fuel (a / 2) (b / 2)
        else escapes capA capB fuel (3 * a) (3 * b + 1)
      else false

private lemma affine_step_even {a b q : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    collatzStep (a * q + b) = (a / 2) * q + b / 2 := by
  have h : a * q + b = 2 * ((a / 2) * q + b / 2) := by
    calc
      a * q + b = (2 * (a / 2)) * q + 2 * (b / 2) := by
        have ha' : 2 * (a / 2) = a := by omega
        have hb' : 2 * (b / 2) = b := by omega
        exact congrArg₂ (fun x y : ℕ => x * q + y) ha'.symm hb'.symm
      _ = _ := by ring
  have he : Even (a * q + b) := ⟨(a / 2) * q + b / 2, by omega⟩
  rw [collatzStep, if_pos he, h]
  omega

private lemma affine_step_odd {a b q : ℕ} (ha : a % 2 = 0) (hb : b % 2 ≠ 0) :
    collatzStep (a * q + b) = (3 * a) * q + (3 * b + 1) := by
  have ha' : 2 * (a / 2) = a := by omega
  have h : a * q + b = 2 * ((a / 2) * q) + b := by
    rw [← mul_assoc, ha']
  have he : ¬ Even (a * q + b) := by
    rintro ⟨k, hk⟩
    omega
  rw [collatzStep, if_neg he]
  ring

private lemma escapes_sound {S : ℕ → Prop} {q capA capB : ℕ}
    (hbound : ∀ x, S x → x ≤ capA * q + capB)
    (hstep : ∀ x, S x → S (collatzStep x)) (fuel a b : ℕ)
    (hs : S (a * q + b)) (he : escapes capA capB fuel a b = true) : False := by
  induction fuel generalizing a b with
  | zero => simp [escapes] at he
  | succ fuel ih =>
    simp only [escapes] at he
    split at he
    · rename_i h
      have hle := Nat.mul_le_mul_right q h.1
      have hlt := h.2
      have hmax := hbound _ hs
      omega
    · split at he
      · rename_i ha
        split at he
        · rename_i hb
          exact ih _ _ (affine_step_even ha hb ▸ hstep _ hs) he
        · rename_i hb
          exact ih _ _ (affine_step_odd ha hb ▸ hstep _ hs) he
      · simp at he

-- Use the least admissible start for each odd residue, since `u > 1`.
private def firstRep (r : ℕ) : ℕ := if r = 1 then 129 else r

private def forwardResidues : Finset ℕ :=
  ({1, 5, 13, 17, 21, 29, 33, 37, 45, 49, 53, 61,
    65, 69, 77, 81, 85, 93, 101, 109, 113, 117} : Finset ℕ)

-- The coefficient starts at `2^7`. At most seven halvings are needed before
-- its parity becomes odd, and an odd step is always followed by a halving.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem residue_table :
    ∀ r : Fin 128, r.val % 2 = 1 →
      (escapes (3 * 128) (3 * firstRep r.val + 1) 15 128 (firstRep r.val) = false ↔
        r.val ∈ forwardResidues) := by
  decide

/-- If the forward orbit of an odd `u > 1` stays at or below `3 * u + 1`, its
residue modulo 128 belongs to this set. -/
theorem forward {S : ℕ → Prop} {u : ℕ} (hu : 1 < u) (hodd : Odd u) (hsu : S u)
    (hbound : ∀ x, S x → 0 < x ∧ x ≤ 3 * u + 1)
    (hstep : ∀ x, S x → S (collatzStep x)) : u % 128 ∈ forwardResidues := by
  let r : Fin 128 := ⟨u % 128, Nat.mod_lt _ (by decide)⟩
  let b := firstRep r.val
  have hrOdd : r.val % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    dsimp [r]
    omega
  have hrepr : ∃ q : ℕ, u = 128 * q + b := by
    by_cases hr : r.val = 1
    · refine ⟨u / 128 - 1, ?_⟩
      dsimp [b, firstRep]
      rw [if_pos hr]
      dsimp [r] at hr ⊢
      omega
    · refine ⟨u / 128, ?_⟩
      dsimp [b, firstRep]
      rw [if_neg hr]
      dsimp [r]
      omega
  obtain ⟨q, hq⟩ := hrepr
  have hbound' : ∀ x, S x → x ≤ (3 * 128) * q + (3 * b + 1) := by
    intro x hx
    have h := (hbound x hx).2
    rw [hq] at h
    omega
  have hstart : S (128 * q + b) := hq ▸ hsu
  have he : escapes (3 * 128) (3 * b + 1) 15 128 b = false := by
    cases h : escapes (3 * 128) (3 * b + 1) 15 128 b with
    | false => rfl
    | true => exact (escapes_sound hbound' hstep 15 128 b hstart h).elim
  exact (residue_table r hrOdd).mp he

private def boundedToOne (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
      if 0 < n ∧ n ≤ cap then
        if n = 1 then true else boundedToOne cap fuel (collatzStep n)
      else false

private lemma boundedToOne_sound {cap : ℕ} (hc : 4 ≤ cap) (fuel n : ℕ)
    (h : boundedToOne cap fuel n = true) :
    ∃ S : ℕ → Prop, S n ∧ (∀ x, S x → 0 < x ∧ x ≤ cap) ∧
      (∀ x, S x → S (collatzStep x)) := by
  induction fuel generalizing n with
  | zero => simp [boundedToOne] at h
  | succ fuel ih =>
    simp only [boundedToOne] at h
    split at h
    · rename_i hn
      split at h
      · rename_i h1
        subst n
        refine ⟨fun x => x = 1 ∨ x = 2 ∨ x = 4, Or.inl rfl, ?_, ?_⟩
        · intro x hx
          omega
        · rintro x (rfl | rfl | rfl) <;> decide
      · obtain ⟨S, hs, hbound, hstep⟩ := ih _ h
        refine ⟨fun x => x = n ∨ S x, Or.inl rfl, ?_, ?_⟩
        · rintro x (rfl | hx)
          · exact hn
          · exact hbound x hx
        · rintro x (rfl | hx)
          · exact Or.inr hs
          · exact Or.inr (hstep x hx)
    · simp at h

private def witness (r : ℕ) : ℕ := if r = 1 then 385 else if r = 109 then 237 else r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem witness_table :
    ∀ r : Fin 128, r.val ∈ forwardResidues →
      let u := witness r.val
      1 < u ∧ u % 2 = 1 ∧ u % 128 = r.val ∧ boundedToOne (3 * u + 1) 35 u = true := by
  decide

/-- Every surviving residue modulo 128 occurs for a forward orbit satisfying the bound. -/
theorem forward_exact (r : Fin 128) : r.val ∈ forwardResidues ↔
    ∃ (u : ℕ) (S : ℕ → Prop), 1 < u ∧ Odd u ∧ u % 128 = r.val ∧ S u ∧
      (∀ x, S x → 0 < x ∧ x ≤ 3 * u + 1) ∧ (∀ x, S x → S (collatzStep x)) := by
  constructor
  · intro hr
    obtain ⟨hu, hodd, hres, h⟩ := witness_table r hr
    let u := witness r.val
    change 1 < u at hu
    change u % 2 = 1 at hodd
    have hc : 4 ≤ 3 * u + 1 := by omega
    obtain ⟨S, hs, hbound, hstep⟩ := boundedToOne_sound hc 35 u h
    exact ⟨u, S, hu, ⟨u / 2, by omega⟩, hres, hs, hbound, hstep⟩
  · rintro ⟨u, S, hu, hodd, hres, hs, hbound, hstep⟩
    rw [← hres]
    exact forward hu hodd hs hbound hstep

end CollatzPeak

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4.H2 := fun _ _ hu ho hs hb hp hf =>
  ⟨CollatzPeak.inverse81 hu ho hs hb hp, CollatzPeak.forward hu ho hs hb hf⟩
