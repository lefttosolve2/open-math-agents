import OMAStatements.S_arxiv_1904_11237
import Mathlib

namespace OMA.Aux1904

open FreeGroup

def om (x y : Bool × Bool) : ℤ :=
  if x.2 = y.2 then
    (if x.1 = true ∧ y.1 = false then 1 else if x.1 = false ∧ y.1 = true then -1 else 0)
  else 0

def cnt : List (Bool × Bool) → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: L => om x y + cnt (y :: L)

theorem om_swap : ∀ x y : Bool × Bool, om y x = -om x y := by decide

theorem om_inv : ∀ x y : Bool × Bool, om (x.1, !x.2) (y.1, !y.2) = om x y := by decide

theorem om_abs : ∀ x y : Bool × Bool, |om x y| ≤ 1 := by decide

theorem cnt_split : ∀ (L₁ : List (Bool × Bool)) (x y : Bool × Bool) (L₂ : List (Bool × Bool)),
    cnt (L₁ ++ x :: y :: L₂) = cnt (L₁ ++ [x]) + om x y + cnt (y :: L₂)
  | [], x, y, L₂ => by simp [cnt]
  | [z], x, y, L₂ => by simp [cnt]; ring
  | z :: w :: L, x, y, L₂ => by
    have := cnt_split (w :: L) x y L₂
    simp only [List.cons_append, cnt] at this ⊢
    rw [this]; ring

theorem cnt_append (L₁ L₂ : List (Bool × Bool)) : |cnt (L₁ ++ L₂) - cnt L₁ - cnt L₂| ≤ 1 := by
  rcases L₁.eq_nil_or_concat' with rfl | ⟨L, x, rfl⟩
  · simp [cnt]
  · cases L₂ with
    | nil => simp [cnt]
    | cons y L₂ =>
      have h := cnt_split L x y L₂
      have e : L ++ [x] ++ y :: L₂ = L ++ x :: y :: L₂ := by simp
      rw [e, h]
      have := om_abs x y
      rw [show cnt (L ++ [x]) + om x y + cnt (y :: L₂) - cnt (L ++ [x]) - cnt (y :: L₂) = om x y by ring]
      exact this

theorem cnt_reverse : ∀ L : List (Bool × Bool), cnt L.reverse = -cnt L
  | [] => by simp [cnt]
  | [x] => by simp [cnt]
  | x :: y :: L => by
    have ih := cnt_reverse (y :: L)
    have h := cnt_split L.reverse y x []
    have e : (x :: y :: L).reverse = L.reverse ++ y :: x :: [] := by simp
    have e' : (y :: L).reverse = L.reverse ++ [y] := by simp
    rw [e, h, ← e', ih, om_swap]
    simp [cnt]

theorem cnt_map : ∀ L : List (Bool × Bool),
    cnt (L.map fun g => (g.1, !g.2)) = cnt L
  | [] => by simp [cnt]
  | [x] => by simp [cnt]
  | x :: y :: L => by
    have ih := cnt_map (y :: L)
    simp only [List.map_cons, cnt] at ih ⊢
    rw [ih, om_inv]

theorem cnt_invRev (L : List (Bool × Bool)) : cnt (invRev L) = -cnt L := by
  rw [invRev, cnt_reverse, cnt_map]

theorem cancel : ∀ (u v : List (Bool × Bool)), IsReduced u → IsReduced v →
    ∃ u' c v', u = u' ++ c ∧ v = invRev c ++ v' ∧ reduce (u ++ v) = u' ++ v' := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro v _ hv; exact ⟨[], [], v, rfl, rfl, by simpa using hv.reduce_eq⟩
  | append_singleton u₀ x ih =>
    intro v hu hv
    cases v with
    | nil => exact ⟨u₀ ++ [x], [], [], by simp, rfl, by simpa using hu.reduce_eq⟩
    | cons y v₀ =>
      by_cases h : y = (x.1, !x.2)
      · subst h
        have hu₀ : IsReduced u₀ := List.IsChain.left_of_append hu
        have hv₀ : IsReduced v₀ := List.IsChain.tail hv
        obtain ⟨u', c, v', h1, h2, h3⟩ := ih v₀ hu₀ hv₀
        refine ⟨u', c ++ [x], v', by simp [h1], by simp [h2, invRev], ?_⟩
        rw [← h3]
        apply reduce.Step.eq
        have : Red.Step (u₀ ++ (x.1, x.2) :: (x.1, !x.2) :: v₀) (u₀ ++ v₀) := Red.Step.not
        simpa using this
      · refine ⟨u₀ ++ [x], [], y :: v₀, by simp, rfl, ?_⟩
        apply IsReduced.reduce_eq
        have h2 : IsReduced ([x] ++ y :: v₀) := by
          rw [List.singleton_append, isReduced_cons_cons]
          refine ⟨fun h1 => ?_, hv⟩
          by_contra hne
          apply h
          rcases x with ⟨a, b⟩
          rcases y with ⟨c, d⟩
          simp only at h1 hne
          subst h1
          cases b <;> cases d <;> simp_all
        have := IsReduced.append_overlap hu h2 (by simp)
        simpa using this

theorem quasi (x y : FreeGroup Bool) :
    |cnt (x * y).toWord - cnt x.toWord - cnt y.toWord| ≤ 3 := by
  obtain ⟨u', c, v', h1, h2, h3⟩ := cancel x.toWord y.toWord isReduced_toWord isReduced_toWord
  rw [toWord_mul, h3, h1, h2]
  have a1 := abs_le.mp (cnt_append u' v')
  have a2 := abs_le.mp (cnt_append u' c)
  have a3 := abs_le.mp (cnt_append (invRev c) v')
  have a4 := cnt_invRev c
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem prod_bound : ∀ ps : List (FreeGroup Bool),
    (∀ p ∈ ps, p.toWord.reverse = p.toWord) → |cnt ps.prod.toWord| ≤ 3 * ps.length
  | [], _ => by simp [cnt]
  | p :: ps, h => by
    have ih := prod_bound ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp : cnt p.toWord = 0 := by
      have := cnt_reverse p.toWord
      rw [h p List.mem_cons_self] at this
      linarith
    have q := abs_le.mp (quasi p ps.prod)
    have ih' := abs_le.mp ih
    rw [List.prod_cons, abs_le]
    push_cast [List.length_cons]
    constructor <;> linarith [q.1, q.2, ih'.1, ih'.2]

def hh : FreeGroup Bool :=
  FreeGroup.mk [(true, true), (false, true), (true, false), (false, false),
    (true, true), (false, true), (true, false), (false, false)]

theorem cnt_hh : cnt hh.toWord = 4 := by
  rw [hh, toWord_mk]
  decide

theorem pow_bound : ∀ n : ℕ, (n : ℤ) ≤ cnt (hh ^ n).toWord
  | 0 => by simp [cnt]
  | n + 1 => by
    have ih := pow_bound n
    have q := abs_le.mp (quasi (hh ^ n) hh)
    rw [pow_succ]
    push_cast
    linarith [q.1, cnt_hh]

end OMA.Aux1904

open OMA.Aux1904 OMA.S_arxiv_1904_11237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) := by
  rintro ⟨R, hR⟩
  obtain ⟨xs, hprod, hpal, hlen⟩ := hR (hh ^ (3 * R + 1), 1)
  have h1 : (xs.map Prod.fst).prod = hh ^ (3 * R + 1) := by
    have := map_list_prod (MonoidHom.fst (FreeGroup Bool) (FreeGroup Bool)) xs
    rw [hprod] at this
    exact this.symm
  have hb := prod_bound (xs.map Prod.fst) (by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    exact (hpal g hg).1)
  rw [h1, List.length_map] at hb
  have hl := pow_bound (3 * R + 1)
  have hb' := (abs_le.mp hb).2
  have : (xs.length : ℤ) ≤ R := by exact_mod_cast hlen
  push_cast at hl
  linarith
