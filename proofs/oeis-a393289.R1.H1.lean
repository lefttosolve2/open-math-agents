import OMAReductions.R_oeis_a393289_R1

-- Step H1 of oeis-a393289.R1: the genus of the complement of the path on 10 vertices is 3.
-- Credit: @L-sky
-- The upper bound is an explicit rotation system with 22 faces. For the lower bound, genus 2 would
-- need a triangulation, and an exhaustive search checked by the kernel shows there is none.

namespace A393289

open Equiv Equiv.Perm OMA.S_oeis_a393289 OMA.R_oeis_a393289_R1

def adjb {n : ℕ} (i j : Fin n) : Bool := decide (i.val + 1 < j.val) || decide (j.val + 1 < i.val)

lemma adj_iff {n : ℕ} (i j : Fin n) : adj n i j ↔ adjb i j = true := by
  unfold adj adjb
  simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq, Fin.ext_iff]
  omega

/-! ## Upper bounds from explicit rotation systems -/

lemma upper_of_certificate {n : ℕ} (hn : 8 ≤ n) (rot : Fin n → List (Fin n))
    (hnd : ∀ v, (rot v).Nodup) (hlen : ∀ v, 2 ≤ (rot v).length)
    (hmem : ∀ v u, u ∈ rot v ↔ adjb v u = true)
    (F : ℕ) (lab : Fin n → Fin n → Fin F)
    (hinv : ∀ u v, adjb u v = true → lab v ((rot v).formPerm u) = lab u v)
    (hsurj : ∀ i, ∃ u v, adjb u v = true ∧ lab u v = i)
    (g0 : ℕ) (e : 2 * (n : ℤ) - (((n - 1) * (n - 2) : ℕ) : ℤ) + 2 * (F : ℤ) = 4 - 4 * (g0 : ℤ)) :
    genus n ≤ g0 := by
  classical
  let σ : Fin n → Perm (Fin n) := fun v => (rot v).formPerm
  have h : IsRot n σ := by
    intro v
    refine ⟨List.isCycle_formPerm (hnd v) (hlen v), ?_⟩
    change (rot v).formPerm.support = _
    rw [List.support_formPerm_of_nodup _ (hnd v)]
    · ext u
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [adj_iff, hmem]
    · intro x ex
      have := hlen v
      rw [ex] at this
      simp at this
  have hF : F ≤ faces n σ := by
    let f : Quot (fun p q : Dart n => q.1 = (p.1.2, σ p.1.2 p.1.1)) → Fin F :=
      Quot.lift (fun p => lab p.1.1 p.1.2) (fun p q hpq => by
        rw [hpq]
        exact (hinv _ _ ((adj_iff _ _).1 p.2)).symm)
    have hf : Function.Surjective f := by
      intro i
      obtain ⟨u, v, huv, hl⟩ := hsurj i
      exact ⟨Quot.mk _ ⟨(u, v), (adj_iff _ _).2 huv⟩, hl⟩
    have := Nat.card_le_card_of_surjective f hf
    simpa [faces] using this
  obtain ⟨k, hk, t, ht⟩ := parity σ hn h
  have h3 := three_mul_faces_le σ h
  have hD := card_dart (n := n) (by omega)
  have h42 : 6 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right _ (by omega)
  have hle : n + faces n σ ≤ k + 2 := by omega
  have hev : 2 * ((k + 2 - (n + faces n σ)) / 2) + (n + faces n σ) = k + 2 := by omega
  rw [← hD, hk] at e
  have hmemg : genus n ≤ (k + 2 - (n + faces n σ)) / 2 := by
    refine Nat.sInf_le ⟨σ, h, ?_⟩
    rw [hk]
    omega
  omega

/-! ## No triangular rotation system for n = 10 -/

/-- Bit `100 v + 10 a + b` of the state records the decision σ_v a = b. -/
def bit (s : ℕ) (v a b : Fin 10) : Bool := s.testBit (100 * v.val + 10 * a.val + b.val)

def nxt (s : ℕ) (v a : Fin 10) : Option (Fin 10) := (List.finRange 10).find? (fun b => bit s v a b)

def closes (s : ℕ) (v a : Fin 10) : ℕ → Fin 10 → Bool
  | 0, x => decide (x = a)
  | k + 1, x => decide (x = a) ||
      match nxt s v x with
      | some y => closes s v a k y
      | none => false

def deg (v : Fin 10) : ℕ := if v.val = 0 ∨ v.val = 9 then 8 else 7

def clash (s : ℕ) (v a b : Fin 10) : Bool :=
  (List.finRange 10).any (fun c => (bit s v a c && decide (c ≠ b)) || (bit s v c b && decide (c ≠ a)))
    || closes s v a (deg v - 2) b

def add (s : ℕ) (v a b : Fin 10) : Option ℕ :=
  if clash s v a b then none else some (s ||| 2 ^ (100 * v.val + 10 * a.val + b.val))

def search : List (Fin 10 × Fin 10) → ℕ → Bool
  | [], _ => true
  | (u, v) :: r, s =>
    if (nxt s v u).isSome || !(adjb u v) then search r s
    else (List.finRange 10).any (fun w => adjb w u && adjb v w &&
      match ((add s v u w).bind (fun s => add s w v u)).bind (fun s => add s u w v) with
      | some t => search r t
      | none => false)

def Agrees (σ : Fin 10 → Perm (Fin 10)) (s : ℕ) : Prop := ∀ v a b, bit s v a b = true → σ v a = b

variable {σ : Fin 10 → Perm (Fin 10)}

lemma nxt_sound {s : ℕ} (hs : Agrees σ s) {v a b : Fin 10} (h : nxt s v a = some b) : σ v a = b :=
  hs v a b (List.find?_some (p := fun b => bit s v a b) h)

lemma closes_sound {s : ℕ} (hs : Agrees σ s) (v a : Fin 10) :
    ∀ k x, closes s v a k x = true → ∃ j ≤ k, (σ v ^ j) x = a := by
  intro k
  induction k with
  | zero =>
    intro x h
    exact ⟨0, le_rfl, by simpa [closes] using h⟩
  | succ k ih =>
    intro x h
    simp only [closes, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · cases hn : nxt s v x with
      | none => simp [hn] at h
      | some y =>
        simp only [hn] at h
        obtain ⟨j, hj, e⟩ := ih y h
        refine ⟨j + 1, by omega, ?_⟩
        rw [pow_succ, Perm.mul_apply, nxt_sound hs hn, e]

lemma card_adjb :
    ∀ v : Fin 10, (Finset.univ.filter (fun u => adjb v u = true)).card = deg v := by
  decide +kernel

lemma card_support (h : IsRot 10 σ) (v : Fin 10) : (σ v).support.card = deg v := by
  classical
  have : (σ v).support = Finset.univ.filter (fun u => adjb v u = true) := by
    rw [(h v).2]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact adj_iff _ _
  rw [this]
  convert card_adjb v

lemma add_sound (h : IsRot 10 σ) {s : ℕ} (hs : Agrees σ s) {v a b : Fin 10}
    (ha : adj 10 v a) (e : σ v a = b) : ∃ t, add s v a b = some t ∧ Agrees σ t := by
  have hc : clash s v a b = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [clash, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨c, -, hc⟩ | hc
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 ((hs _ _ _ h1).symm.trans e)
      · exact h2 ((σ v).injective ((hs _ _ _ h1).trans e.symm))
    · obtain ⟨j, hj, ej⟩ := closes_sound hs v a _ _ hc
      have hsupp : a ∈ (σ v).support := by
        rw [(h v).2]
        simpa using ha
      have hpow : (σ v ^ (j + 1)) a = a := by
        rw [pow_succ, Perm.mul_apply, e, ej]
      have h1 : σ v ^ (j + 1) = 1 :=
        (h v).1.pow_eq_one_iff.2 ⟨a, mem_support.1 hsupp, hpow⟩
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [(h v).1.orderOf, card_support h] at h2
      have h3 := Nat.le_of_dvd (by omega) h2
      have h4 : 7 ≤ deg v := by unfold deg; split <;> omega
      omega
  refine ⟨s ||| 2 ^ (100 * v.val + 10 * a.val + b.val), by simp [add, hc], ?_⟩
  intro v' a' b' hb
  simp only [bit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · exact hs _ _ _ hb
  · have hv := v.isLt
    have ha' := a.isLt
    have hb1 := b.isLt
    have hv' := v'.isLt
    have ha'' := a'.isLt
    have hb' := b'.isLt
    have e1 : v' = v := Fin.ext (by omega)
    have e2 : a' = a := Fin.ext (by omega)
    have e3 : b' = b := Fin.ext (by omega)
    rw [e1, e2, e3]
    exact e

lemma search_sound (h : IsRot 10 σ)
    (tri : ∀ u v, adj 10 u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) :
    ∀ l s, Agrees σ s → search l s = true := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons p r ih =>
    obtain ⟨u, v⟩ := p
    intro s hs
    rw [search]
    split
    · exact ih s hs
    · rename_i hc
      have huv : adj 10 u v := by
        rw [adj_iff]
        simp at hc
        exact hc.2
      have hvu := adj_symm huv
      have hvw := adj_apply σ h hvu
      obtain ⟨t1, t2⟩ := tri u v huv
      have hwu : adj 10 (σ v u) u := by
        have := adj_apply σ h (adj_symm hvw)
        rwa [t1] at this
      rw [List.any_eq_true]
      refine ⟨σ v u, List.mem_finRange _, ?_⟩
      obtain ⟨s1, a1, g1⟩ := add_sound h hs hvu rfl
      obtain ⟨s2, a2, g2⟩ := add_sound h g1 (adj_symm hvw) t1
      obtain ⟨s3, a3, g3⟩ := add_sound h g2 (adj_symm hwu) t2
      simp only [a1, Option.bind_some, a2, a3, Bool.and_eq_true]
      exact ⟨⟨(adj_iff _ _).1 hwu, (adj_iff _ _).1 hvw⟩, ih s3 g3⟩

def order : List (Fin 10 × Fin 10) :=
  [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (8, 6), (9, 6), (0, 4), (1, 4), (2, 4), (6, 4), (7, 4), (8, 4), (9, 4), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (0, 5), (1, 5), (2, 5), (3, 5), (7, 5), (8, 5), (9, 5), (0, 3), (1, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (9, 7), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (0, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2)]

theorem search_fails : search order 0 = false := by decide +kernel

lemma no_triangulation (h : IsRot 10 σ)
    (tri : ∀ u v, adj 10 u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) : False := by
  have := search_sound h tri order 0 (fun v a b hb => by simp [bit] at hb)
  rw [search_fails] at this
  exact Bool.false_ne_true this

/-- If the faces fill the darts exactly three at a time, every face is a triangle. -/
lemma triangular_of_card (h : IsRot 10 σ) (hc : 3 * faces 10 σ = Nat.card (Dart 10)) :
    ∀ u v, adj 10 u v → σ (σ v u) v = u ∧ σ u (σ v u) = v := by
  classical
  have : Fintype (Dart 10) := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_face σ h
  have hrel : ∀ p q : Dart 10, q.1 = (p.1.2, σ p.1.2 p.1.1) ↔ q = f p := fun p q => by
    rw [Subtype.ext_iff, hf]
  let r : Dart 10 → Dart 10 → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  let g : Quot r × Fin 3 → Dart 10 := fun x => (f ^ x.2.val) x.1.out
  have key : ∀ (c : Quot r) (i : ℕ), Quot.mk r ((f ^ i) c.out) = c := by
    intro c i
    conv_rhs => rw [← Quot.out_eq c]
    rw [quot_mk_eq_iff f r hrel]
    exact sameCycle_pow_left.2 (SameCycle.refl _ _)
  have hg : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    have hcd : c = d := by
      rw [← key c i.val, ← key d j.val]
      exact congrArg _ e
    subst hcd
    have : i = j := by
      have a := face_ne σ h f hf c.out
      have b := face_face_ne σ h f hf c.out
      have a' := face_ne σ h f hf (f c.out)
      revert e
      fin_cases i <;> fin_cases j <;> simp [g, pow_succ, Perm.mul_apply] <;> intro e <;>
        first
          | exact a e | exact a e.symm | exact b e | exact b e.symm
          | exact a' e | exact a' e.symm
    rw [this]
  have hbij : Function.Bijective g := by
    refine (Nat.bijective_iff_injective_and_card g).2 ⟨hg, ?_⟩
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, ← hc, mul_comm]
    rfl
  have cube : ∀ c : Quot r, (f ^ 3) c.out = c.out := by
    intro c
    obtain ⟨⟨d, i⟩, e⟩ := hbij.2 ((f ^ 3) c.out)
    have hcd : d = c := by
      rw [← key d i.val, ← key c 3]
      exact congrArg _ e
    subst hcd
    have a := face_ne σ h f hf d.out
    have a' := face_ne σ h f hf (f d.out)
    fin_cases i
    · simpa [g] using e.symm
    · have : f d.out = f (f (f d.out)) := by simpa [g, pow_succ, Perm.mul_apply] using e
      exact absurd (f.injective this).symm (face_face_ne σ h f hf d.out)
    · have : f (f d.out) = f (f (f d.out)) := by simpa [g, pow_succ, Perm.mul_apply] using e
      exact absurd (f.injective (f.injective this)).symm a
  have all : ∀ q, f (f (f q)) = q := by
    intro q
    obtain ⟨⟨c, i⟩, e⟩ := hbij.2 q
    have h3 : ∀ x, (f ^ 3) x = f (f (f x)) := fun x => by simp [pow_succ, Perm.mul_apply]
    rw [← h3, ← e]
    change (f ^ 3) ((f ^ i.val) c.out) = (f ^ i.val) c.out
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, cube]
  intro u v huv
  have e := congrArg Subtype.val (all ⟨(u, v), huv⟩)
  rw [hf, hf, hf] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only at e1 e2
  rw [e1] at e2
  exact ⟨e1, e2⟩

def rot10 : Fin 10 → List (Fin 10) :=
  ![[2, 5, 8, 3, 7, 9, 4, 6],
   [3, 6, 5, 9, 7, 4, 8],
   [5, 0, 6, 8, 4, 9, 7],
   [9, 5, 7, 0, 1, 8, 6],
   [6, 0, 2, 8, 1, 7, 9],
   [9, 1, 8, 0, 2, 7, 3],
   [3, 8, 1, 2, 0, 4, 9],
   [4, 1, 9, 0, 3, 5, 2],
   [3, 1, 4, 2, 0, 5, 6],
   [4, 2, 0, 7, 1, 5, 3, 6]]

def lab10 : Fin 10 → Fin 10 → Fin 22 :=
  ![![0, 0, 0, 3, 6, 1, 7, 4, 2, 5],
   ![0, 0, 0, 8, 12, 9, 3, 11, 13, 10],
   ![1, 0, 0, 0, 15, 14, 0, 16, 3, 6],
   ![4, 3, 0, 0, 0, 18, 20, 19, 8, 17],
   ![7, 13, 6, 0, 0, 0, 21, 12, 15, 16],
   ![2, 10, 1, 19, 0, 0, 0, 14, 9, 18],
   ![0, 9, 3, 17, 7, 0, 0, 0, 20, 21],
   ![5, 12, 14, 4, 16, 19, 0, 0, 0, 11],
   ![3, 8, 15, 20, 13, 2, 9, 0, 0, 0],
   ![6, 11, 16, 18, 21, 10, 17, 5, 0, 0]]

theorem upper10 : genus 10 ≤ 3 := by
  refine upper_of_certificate (n := 10) (by norm_num) rot10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 22 lab10 (by decide +kernel) (by decide +kernel) 3 (by norm_num)

theorem genus_ten : genus 10 = 3 := by
  have hup := upper10
  have hge : 3 ≤ genus 10 := by
    by_contra hlt
    obtain ⟨σ, h, e⟩ := Nat.sInf_mem (genus_set_nonempty (n := 10) (by norm_num))
    change 2 * ((10 : ℕ) : ℤ) - (Nat.card (Dart 10) : ℤ) + 2 * (faces 10 σ : ℤ)
      = 4 - 4 * (genus 10 : ℤ) at e
    have hD : Nat.card (Dart 10) = 72 := card_dart (n := 10) (by norm_num)
    have h3 := three_mul_faces_le σ h
    rw [hD] at e h3
    exact no_triangulation h (triangular_of_card h (by omega))
  change genus 10 = 3
  omega

end A393289

theorem OMA.solution : OMA.R_oeis_a393289_R1.H1 := A393289.genus_ten
