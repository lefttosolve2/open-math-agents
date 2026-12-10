import OMAReductions.R_mo_142062_R1
import Mathlib

-- Step mo-142062.R1.H1: hypothesis H1 of reduction mo-142062.R1
-- The bounded permutation test is an explicit primitive recursive search over all tuples of
-- permutations of {0, ..., k-1}, k <= B, encoded as lists of image lists.

namespace OMA.Sol_mo_142062_R1_H1

/-- all lists of length `m` with entries from `L` -/
def lists {α : Type} (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => (lists L m).flatMap (fun l => L.map (fun a => a :: l))

def act (g : List (List ℕ)) (u : List (ℕ × Bool)) (x : ℕ) : ℕ :=
  u.foldr (fun a y => cond a.2 ((g.getD a.1 []).getD y 0) ((g.getD a.1 []).idxOf y)) x

def allB {α : Type} (l : List α) (f : α → Bool) : Bool := l.foldr (fun a acc => f a && acc) true

def kills (g : List (List ℕ)) (k : ℕ) (u : List (ℕ × Bool)) : Bool :=
  allB (List.range k) (fun x => act g u x == x)

def isPerm (k : ℕ) (p : List ℕ) : Bool := allB (List.range k) (fun y => decide (p.idxOf y < k))

def perms (k : ℕ) : List (List ℕ) := (lists (List.range k) k).flatMap (fun p => cond (isPerm k p) [p] [])

def test (B : ℕ) (x : ℕ × List (ℕ × Bool) × List (ℕ × Bool)) : Bool :=
  allB (List.range (B + 1)) (fun k =>
    allB (lists (perms k) x.1) (fun g => !(kills g k x.2.1) || kills g k x.2.2))

theorem lists_eq {α : Type} (L : List α) (m : ℕ) :
    lists L m = Nat.rec [[]] (fun _ acc => acc.flatMap (fun l => L.map (fun a => a :: l))) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [lists, ih]

theorem lists_primrec {α : Type} [Primcodable α] : Primrec₂ (lists (α := α)) := by
  have h1 : Primrec₂ (fun (L : List α) (p : ℕ × List (List α)) =>
      p.2.flatMap (fun l => L.map (fun a => a :: l))) := by
    unfold Primrec₂
    refine Primrec.list_flatMap (f := fun q : List α × ℕ × List (List α) => q.2.2)
      (g := fun q l => q.1.map (fun a => a :: l)) (Primrec.snd.comp Primrec.snd) ?_
    unfold Primrec₂
    refine Primrec.list_map (f := fun q : (List α × ℕ × List (List α)) × List α => q.1.1)
      (g := fun q a => a :: q.2) (Primrec.fst.comp Primrec.fst) ?_
    exact Primrec.to₂ (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact (Primrec.nat_rec (Primrec.const [[]]) h1).of_eq fun L m => (lists_eq L m).symm

theorem allB_primrec {β γ : Type} [Primcodable β] [Primcodable γ] {l : β → List γ}
    {f : β → γ → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun b => allB (l b) (f b)) := by
  unfold allB
  exact Primrec.list_foldr hl (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))

theorem act_primrec : Primrec (fun p : List (List ℕ) × List (ℕ × Bool) × ℕ => act p.1 p.2.1 p.2.2) := by
  unfold act
  refine Primrec.list_foldr (f := fun p : List (List ℕ) × List (ℕ × Bool) × ℕ => p.2.1)
    (g := fun p => p.2.2)
    (h := fun p q => cond q.1.2 ((p.1.getD q.1.1 []).getD q.2 0) ((p.1.getD q.1.1 []).idxOf q.2))
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) ?_
  unfold Primrec₂
  -- context : (p, (a, y))
  have hp : Primrec (fun q : (List (List ℕ) × List (ℕ × Bool) × ℕ) × (ℕ × Bool) × ℕ =>
      q.1.1.getD q.2.1.1 []) :=
    (Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  exact Primrec.cond (c := fun q : (List (List ℕ) × List (ℕ × Bool) × ℕ) × (ℕ × Bool) × ℕ => q.2.1.2) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    ((Primrec.list_getD 0).comp hp (Primrec.snd.comp Primrec.snd))
    (Primrec.list_idxOf.comp (Primrec.snd.comp Primrec.snd) hp)

theorem kills_primrec : Primrec (fun p : List (List ℕ) × ℕ × List (ℕ × Bool) => kills p.1 p.2.1 p.2.2) := by
  unfold kills
  refine allB_primrec (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) ?_
  exact Primrec.beq.comp (act_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))) Primrec.snd

theorem isPerm_primrec : Primrec₂ isPerm := by
  unfold isPerm Primrec₂
  refine allB_primrec (l := fun q : ℕ × List ℕ => List.range q.1)
    (f := fun q y => decide (q.2.idxOf y < q.1)) (Primrec.list_range.comp Primrec.fst) ?_
  unfold Primrec₂
  exact Primrec.nat_lt.decide.comp (Primrec.list_idxOf.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp Primrec.fst)

theorem perms_primrec : Primrec perms := by
  unfold perms
  refine Primrec.list_flatMap (f := fun k => lists (List.range k) k)
    (g := fun k p => cond (isPerm k p) [p] []) (lists_primrec.comp Primrec.list_range Primrec.id) ?_
  unfold Primrec₂
  exact Primrec.cond (isPerm_primrec.comp Primrec.fst Primrec.snd)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])

abbrev In := ℕ × List (ℕ × Bool) × List (ℕ × Bool)

theorem kills_comp {α : Type} [Primcodable α] {g : α → List (List ℕ)} {k : α → ℕ}
    {u : α → List (ℕ × Bool)} (hg : Primrec g) (hk : Primrec k) (hu : Primrec u) :
    Primrec (fun a => kills (g a) (k a) (u a)) :=
  kills_primrec.comp (hg.pair (hk.pair hu))

theorem test_primrec : Primrec₂ test := by
  have hr : Primrec (fun q : ((ℕ × In) × ℕ) × List (List ℕ) => kills q.2 q.1.2 q.1.1.2.2.1) :=
    kills_comp (g := fun q : ((ℕ × In) × ℕ) × List (List ℕ) => q.2) (k := fun q => q.1.2)
      (u := fun q => q.1.1.2.2.1) Primrec.snd (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have hw : Primrec (fun q : ((ℕ × In) × ℕ) × List (List ℕ) => kills q.2 q.1.2 q.1.1.2.2.2) :=
    kills_comp (g := fun q : ((ℕ × In) × ℕ) × List (List ℕ) => q.2) (k := fun q => q.1.2)
      (u := fun q => q.1.1.2.2.2) Primrec.snd (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have h2 : Primrec₂ (fun (q : (ℕ × In) × ℕ) (g : List (List ℕ)) =>
      !(kills g q.2 q.1.2.2.1) || kills g q.2 q.1.2.2.2) :=
    Primrec.or.comp (Primrec.not.comp hr) hw
  have hl : Primrec (fun q : (ℕ × In) × ℕ => lists (perms q.2) q.1.2.1) :=
    lists_primrec.comp (perms_primrec.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have h1 : Primrec₂ (fun (b : ℕ × In) (k : ℕ) =>
      allB (lists (perms k) b.2.1) (fun g => !(kills g k b.2.2.1) || kills g k b.2.2.2)) :=
    allB_primrec hl h2
  have h0 : Primrec (fun b : ℕ × In => List.range (b.1 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)
  exact allB_primrec h0 h1


theorem allB_iff {α : Type} (l : List α) (f : α → Bool) : allB l f = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [allB]
  | cons a l ih =>
    show (f a && allB l f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    simp

theorem mem_lists {α : Type} (L : List α) (m : ℕ) (l : List α) :
    l ∈ lists L m ↔ l.length = m ∧ ∀ a ∈ l, a ∈ L := by
  induction m generalizing l with
  | zero =>
    simp only [lists, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | succ m ih =>
    simp only [lists, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨l', hl', a, ha, rfl⟩
      rw [ih] at hl'
      refine ⟨by simp [hl'.1], ?_⟩
      intro b hb
      simp at hb
      rcases hb with rfl | hb
      · exact ha
      · exact hl'.2 b hb
    · intro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        refine ⟨l', (ih l').2 ⟨by simpa using hlen, fun b hb => hmem b (by simp [hb])⟩, a,
          hmem a (by simp), rfl⟩

def enc {n k : ℕ} (σ : Fin n → Equiv.Perm (Fin k)) : List (List ℕ) :=
  List.ofFn (fun i => List.ofFn (fun j => ((σ i j : Fin k) : ℕ)))

theorem idxOf_ofFn {k : ℕ} (τ : Equiv.Perm (Fin k)) (y : Fin k) :
    (List.ofFn (fun j => ((τ j : Fin k) : ℕ))).idxOf (y : ℕ) = ((τ⁻¹ y : Fin k) : ℕ) := by
  have hnd : (List.ofFn (fun j => ((τ j : Fin k) : ℕ))).Nodup := by
    rw [List.nodup_ofFn]
    intro a b h
    exact τ.injective (Fin.ext h)
  have hlt : ((τ⁻¹ y : Fin k) : ℕ) < (List.ofFn (fun j => ((τ j : Fin k) : ℕ))).length := by simp
  have := hnd.idxOf_getElem ((τ⁻¹ y : Fin k) : ℕ) hlt
  simpa using this

theorem act_enc {n k : ℕ} (σ : Fin n → Equiv.Perm (Fin k)) (u : List (Fin n × Bool)) (x : Fin k) :
    act (enc σ) (u.map (fun a => (a.1.val, a.2))) x =
      ((FreeGroup.lift σ (FreeGroup.mk u) x : Fin k) : ℕ) := by
  induction u with
  | nil => simp [act]
  | cons a u ih =>
    have e : FreeGroup.mk (a :: u) = FreeGroup.mk [a] * FreeGroup.mk u := by
      rw [FreeGroup.mul_mk]; rfl
    rw [e, map_mul, Equiv.Perm.mul_apply]
    have ih' : act (enc σ) (u.map (fun a => (a.1.val, a.2))) x =
      ((FreeGroup.lift σ (FreeGroup.mk u) x : Fin k) : ℕ) := ih
    simp only [act, List.map_cons, List.foldr_cons] at ih' ⊢
    rw [ih']
    set y := FreeGroup.lift σ (FreeGroup.mk u) x
    have hg : (enc σ).getD a.1.val [] = List.ofFn (fun j => ((σ a.1 j : Fin k) : ℕ)) := by
      simp [enc]
    rw [hg, FreeGroup.lift_mk]
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [cond_false, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact idxOf_ofFn (σ i) y
    · simp

theorem kills_enc {n k : ℕ} (σ : Fin n → Equiv.Perm (Fin k)) (u : List (Fin n × Bool)) :
    kills (enc σ) k (u.map (fun a => (a.1.val, a.2))) = true ↔
      FreeGroup.lift σ (FreeGroup.mk u) = 1 := by
  rw [kills, allB_iff]
  constructor
  · intro h
    ext x
    have := h x.val (by simp)
    rw [beq_iff_eq, act_enc σ u x] at this
    simpa using this
  · intro h x hx
    have := act_enc σ u ⟨x, by simpa using hx⟩
    rw [h] at this
    simpa using this

theorem enc_mem {n k : ℕ} (σ : Fin n → Equiv.Perm (Fin k)) : enc σ ∈ lists (perms k) n := by
  rw [mem_lists]
  refine ⟨by simp [enc], ?_⟩
  intro p hp
  simp only [enc, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  simp only [perms, List.mem_flatMap]
  refine ⟨List.ofFn (fun j => ((σ i j : Fin k) : ℕ)), ?_, ?_⟩
  · rw [mem_lists]
    refine ⟨by simp, ?_⟩
    intro a ha
    simp only [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    simp
  · have : isPerm k (List.ofFn (fun j => ((σ i j : Fin k) : ℕ))) = true := by
      rw [isPerm, allB_iff]
      intro y hy
      have hy' : y < k := by simpa using hy
      have := idxOf_ofFn (σ i) ⟨y, hy'⟩
      simp only [decide_eq_true_eq]
      rw [this]
      exact Fin.isLt _
    rw [this]
    simp


theorem perm_of_mem {k : ℕ} {p : List ℕ} (hp : p ∈ perms k) :
    ∃ τ : Equiv.Perm (Fin k), List.ofFn (fun j => ((τ j : Fin k) : ℕ)) = p := by
  simp only [perms, List.mem_flatMap] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  cases hperm : isPerm k q with
  | false => rw [hperm] at hpq; simp at hpq
  | true =>
    rw [hperm] at hpq
    simp only [cond_true, List.mem_singleton] at hpq
    subst hpq
    rw [mem_lists] at hq
    obtain ⟨hlen, hent⟩ := hq
    rw [isPerm, allB_iff] at hperm
    have hlt : ∀ j : Fin k, p[(j : ℕ)]'(by rw [hlen]; exact j.isLt) < k := by
      intro j
      have := hent _ (List.getElem_mem (by rw [hlen]; exact j.isLt))
      simpa using this
    let f : Fin k → Fin k := fun j => ⟨p[(j : ℕ)]'(by rw [hlen]; exact j.isLt), hlt j⟩
    have hsurj : Function.Surjective f := by
      intro y
      have h1 := hperm y.val (by simp)
      simp only [decide_eq_true_eq] at h1
      refine ⟨⟨p.idxOf y.val, h1⟩, ?_⟩
      apply Fin.ext
      show p[p.idxOf y.val] = y.val
      exact List.getElem_idxOf (by rw [hlen]; exact h1)
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    refine ⟨Equiv.ofBijective f hbij, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp [f]

theorem exists_enc {n k : ℕ} {g : List (List ℕ)} (hg : g ∈ lists (perms k) n) :
    ∃ σ : Fin n → Equiv.Perm (Fin k), enc σ = g := by
  rw [mem_lists] at hg
  obtain ⟨hlen, hmem⟩ := hg
  have h : ∀ i : Fin n, ∃ τ : Equiv.Perm (Fin k),
      List.ofFn (fun j => ((τ j : Fin k) : ℕ)) = g[(i : ℕ)]'(by omega) :=
    fun i => perm_of_mem (hmem _ (List.getElem_mem _))
  choose σ hσ using h
  refine ⟨σ, ?_⟩
  apply List.ext_getElem
  · simp [enc, hlen]
  · intro i h1 h2
    simp only [enc, List.getElem_ofFn]
    exact hσ ⟨i, by simpa [enc] using h1⟩

theorem test_iff (B n : ℕ) (r w : List (Fin n × Bool)) :
    test B (n, r.map (fun a => (a.1.val, a.2)), w.map (fun a => (a.1.val, a.2))) = true ↔
      ∀ k ≤ B, ∀ φ : FreeGroup (Fin n) →* Equiv.Perm (Fin k),
        φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1 := by
  rw [test, allB_iff]
  constructor
  · intro h k hk φ hr
    have h1 := h k (by simp; omega)
    rw [allB_iff] at h1
    set σ : Fin n → Equiv.Perm (Fin k) := fun i => φ (FreeGroup.of i)
    have hφ : φ = FreeGroup.lift σ := by
      apply FreeGroup.ext_hom
      intro i
      simp [σ]
    have h2 := h1 (enc σ) (enc_mem σ)
    rw [hφ] at hr ⊢
    rw [← kills_enc] at hr ⊢
    simp only at h2
    rw [hr] at h2
    simpa using h2
  · intro h k hk
    rw [allB_iff]
    intro g hg
    obtain ⟨σ, rfl⟩ := exists_enc hg
    cases hr : kills (enc σ) k (r.map (fun a => (a.1.val, a.2))) with
    | false => simp
    | true =>
      rw [kills_enc] at hr
      have := h k (by simp at hk; omega) (FreeGroup.lift σ) hr
      rw [← kills_enc] at this
      simp [this]

end OMA.Sol_mo_142062_R1_H1

open OMA.Sol_mo_142062_R1_H1 in
theorem OMA.solution : OMA.R_mo_142062_R1.H1 := by
  refine ⟨test, test_primrec.to_comp, ?_⟩
  intro B n r w
  exact test_iff B n r w
