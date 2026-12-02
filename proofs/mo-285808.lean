import OMAStatements.S_mo_285808

open OMA.S_mo_285808

namespace Greedy

def closest (u t v : Vertex) : Prop := adj u v ∧ ∀ w, adj u w → ambient v t ≤ ambient w t

theorem gap_zero (i j : ℤ) : gap i j=0 ↔ i=j := by simp [gap,sub_eq_zero]
theorem gap_symm (i j : ℤ) : gap i j=gap j i := by unfold gap; omega
theorem gap_triangle (i j k : ℤ) : gap i k ≤ gap i j + gap j k := by
  unfold gap
  omega

theorem squash_bounds (n : ℕ) : 0 ≤ squash n ∧ squash n < 2 := by
  unfold squash
  split_ifs with h
  · norm_num
  · have hden : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hu := (div_le_one (by positivity : (0:ℝ)<n+1)).2 hden
    have hl : (0:ℝ) < 1/(n+1) := by positivity
    constructor <;> linarith

theorem squash_mono : StrictMono squash := by
  intro a b h
  have nb : b≠0 := by omega
  by_cases za : a=0
  · subst a
    simp [squash,nb]
    have hu := (div_le_one (by positivity : (0:ℝ)<b+1)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) b] : (1:ℝ)≤b+1)
    rw [one_div] at hu
    linarith
  · simp only [squash,if_neg za,if_neg nb]
    have hab : (a:ℝ)+1 < b+1 := by exact_mod_cast Nat.add_lt_add_right h 1
    have := one_div_lt_one_div_of_lt (by positivity : (0:ℝ)<a+1) hab
    linarith

theorem squash_one (n : ℕ) (hn : n≠0) : 1 ≤ squash n := by
  rw [squash,if_neg hn]
  have := (div_le_one (by positivity : (0:ℝ)<n+1)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)≤n+1)
  linarith

theorem metric_laws :
    (∀ u v, 0 ≤ ambient u v) ∧ (∀ u v, ambient u v=0 ↔ u=v) ∧
    (∀ u v, ambient u v=ambient v u) ∧
    (∀ u v t, ambient u t ≤ ambient u v + ambient v t) := by
  refine ⟨fun u v => by unfold ambient; have := (squash_bounds (gap u.2 v.2)).1; positivity,?_,?_,?_⟩
  · intro u v
    constructor
    · intro h
      unfold ambient at h
      have hz := (squash_bounds (gap u.2 v.2)).1
      have hx : (gap u.1 v.1 : ℝ) = 0 := by
        have : (0:ℝ) ≤ gap u.1 v.1 := by positivity
        linarith
      have gx : gap u.1 v.1=0 := by exact_mod_cast hx
      apply Prod.ext ((gap_zero _ _).mp gx)
      apply (gap_zero _ _).mp
      by_contra hn
      have := squash_one _ hn
      linarith
    · rintro rfl
      simp [ambient,gap,squash]
  · intro u v
    rw [ambient,ambient,gap_symm u.1 v.1,gap_symm u.2 v.2]
  · intro u v t
    have hx : (gap u.1 t.1 : ℝ) ≤ gap u.1 v.1 + gap v.1 t.1 := by exact_mod_cast gap_triangle u.1 v.1 t.1
    have hy : squash (gap u.2 t.2) ≤ squash (gap u.2 v.2) + squash (gap v.2 t.2) := by
      by_cases huv : u.2=v.2
      · simp [huv,gap,squash]
      by_cases hvt : v.2=t.2
      · simp [hvt,gap,squash]
      have h₁ := squash_one _ (fun h => huv ((gap_zero _ _).mp h))
      have h₂ := squash_one _ (fun h => hvt ((gap_zero _ _).mp h))
      have h₃ := (squash_bounds (gap u.2 t.2)).2
      linarith
    unfold ambient
    linarith

def toward (i j : ℤ) := if i<j then i+1 else i-1
theorem toward_props (i j : ℤ) (h : i ≠ j) :
    gap i (toward i j)=1 ∧ gap (toward i j) j+1=gap i j := by
  unfold gap toward
  split_ifs <;> omega

theorem across (u t : Vertex) (h : u.1 ≠ t.1) : 3 ≤ ambient u t := by
  have g : 1 ≤ gap u.1 t.1 := by have := gap_zero u.1 t.1; omega
  have gr : (1:ℝ) ≤ gap u.1 t.1 := by exact_mod_cast g
  have s := (squash_bounds (gap u.2 t.2)).1
  unfold ambient
  linarith

theorem same (u t : Vertex) (h : u.1=t.1) : ambient u t=squash (gap u.2 t.2) := by
  simp [ambient,h,gap]

theorem step (u t : Vertex) (h : u≠t) :
    (∃ v, closest u t v) ∧ ∀ v, closest u t v → hops v t+1=hops u t := by
  by_cases hx : u.1=t.1
  · have hy : u.2≠t.2 := fun e => h (Prod.ext hx e)
    let z : Vertex := (u.1,toward u.2 t.2)
    obtain ⟨e,d⟩ := toward_props _ _ hy
    have az : adj u z := Or.inr ⟨rfl,e⟩
    have zx : z.1=t.1 := hx
    have dz : gap z.2 t.2 + 1 = gap u.2 t.2 := d
    have best : closest u t z := by
      refine ⟨az,fun w aw => ?_⟩
      rw [same z t zx]
      rcases aw with ⟨ne,_⟩ | ⟨eq,unit⟩
      · have far := across w t (by grind)
        have near := (squash_bounds (gap z.2 t.2)).2
        linarith
      · rw [same w t (eq ▸ hx)]
        apply squash_mono.monotone
        have tri := gap_triangle u.2 w.2 t.2
        omega
    refine ⟨⟨z,best⟩,fun v bv => ?_⟩
    have cmp := bv.2 z az
    rw [same z t zx] at cmp
    have vx : v.1=t.1 := by
      by_contra ne
      have far := across v t ne
      have near := (squash_bounds (gap z.2 t.2)).2
      linarith
    rw [same v t vx] at cmp
    have cg := squash_mono.le_iff_le.mp cmp
    have unit : gap u.2 v.2=1 := by rcases bv.1 with ⟨ne,_⟩ | ⟨_,unit⟩ <;> grind
    have tri := gap_triangle u.2 v.2 t.2
    simp only [hops,if_pos vx,if_pos hx,zero_add]
    omega
  · let z : Vertex := (t.1,u.2)
    have az : adj u z := Or.inl ⟨hx,rfl⟩
    have best : closest u t z := by
      refine ⟨az,fun w aw => ?_⟩
      rw [same z t rfl]
      by_cases wx : w.1=t.1
      · have wy : w.2=u.2 := by rcases aw with ⟨_,eq⟩ | ⟨eq,_⟩ <;> grind
        rw [same w t wx,wy]
      · have far := across w t wx
        have near := (squash_bounds (gap z.2 t.2)).2
        linarith
    refine ⟨⟨z,best⟩,fun v bv => ?_⟩
    have cmp := bv.2 z az
    rw [same z t rfl] at cmp
    have vx : v.1=t.1 := by
      by_contra ne
      have far := across v t ne
      have near := (squash_bounds (gap z.2 t.2)).2
      linarith
    have vy : u.2=v.2 := by rcases bv.1 with ⟨_,eq⟩ | ⟨eq,_⟩ <;> grind
    simp [hops,if_neg hx,vx,vy,add_comm]

theorem telescope {V : Type*} {R : V → V → Prop} {rank : V → ℕ}
    (drop : ∀ u v, R u v → rank v+1=rank u) {u v : V} {n : ℕ} (w : walk R n u v) :
    rank v+n=rank u := by
  induction n generalizing u with
  | zero => change u=v at w; simp [w]
  | succ n ih =>
    obtain ⟨z,uz,zv⟩ := w
    have := drop _ _ uz
    have := ih zv
    omega

theorem reach {V : Type*} {R : V → V → Prop} (t : V) (rank : V → ℕ)
    (zero : ∀ u, rank u=0 ↔ u=t)
    (next : ∀ u, u≠t → ∃ v, R u v ∧ rank v+1=rank u)
    (u : V) : walk R (rank u) u t := by
  generalize hn : rank u=n
  induction n generalizing u with
  | zero => exact (zero u).mp hn
  | succ n ih =>
    have ne : u ≠ t := fun eq => by have := (zero u).mpr eq; omega
    obtain ⟨v,e,hv⟩ := next u ne
    exact ⟨v,e,ih _ (by omega)⟩

theorem local_global {V : Type*} (R : V → V → Prop) (d : V → V → ℝ) (r : V → V → ℕ)
    (zero : ∀ u t, r u t=0 ↔ u=t)
    (existsMin : ∀ u t, u≠t → ∃ v, routing R d t u v) :
    (∀ u t v, routing R d t u v → r v t+1=r u t) ↔
    ((∀ u t, walk (routing R d t) (r u t) u t) ∧
     (∀ u t n, walk (routing R d t) n u t → n=r u t) ∧
     (∀ u t v n, walk (routing R d t) n u v → n≤r u t)) := by
  constructor
  · intro drop
    refine ⟨fun u t => reach t (r · t) (zero · t) (fun w h => ?_) u,?_,?_⟩
    · obtain ⟨z,e⟩ := existsMin w t h
      exact ⟨z,e,drop w t z e⟩
    · intro u t n w
      have := telescope (rank:=(r · t)) (fun a b => drop a t b) w
      simpa [(zero t t).mpr rfl] using this
    · intro u t v n w
      have := telescope (rank:=(r · t)) (fun a b => drop a t b) w
      omega
  · rintro ⟨existsPath,exactLen,_⟩ u t v e
    exact exactLen u t (r v t + 1) ⟨v,e,existsPath v t⟩

theorem hops_zero (u t : Vertex) : hops u t=0 ↔ u=t := by
  unfold hops
  split_ifs with h
  · simp only [zero_add,gap_zero]
    exact ⟨Prod.ext h,fun e => e ▸ rfl⟩
  · simp only [Nat.add_eq_zero_iff,one_ne_zero,false_and]
    exact ⟨False.elim,fun e => h (e ▸ rfl)⟩

theorem lower {n : ℕ} {u t : Vertex} (w : walk adj n u t) : hops u t ≤ n := by
  induction n generalizing u with
  | zero => change u=t at w; simp [(hops_zero u t).mpr w]
  | succ n ih =>
    obtain ⟨v,e,rest⟩ := w
    have bound := ih rest
    have tri := gap_triangle u.2 v.2 t.2
    unfold hops at *
    rcases e with ⟨_,eq⟩ | ⟨eq,unit⟩
    · rw [eq]
      split_ifs at * <;> omega
    · rw [eq]
      split_ifs at * <;> omega

theorem forgetWalk {V : Type*} {R T : V → V → Prop} (sub : ∀ u v, R u v → T u v)
    {n : ℕ} {u t : V} (w : walk R n u t) : walk T n u t := by
  induction n generalizing u with
  | zero => exact w
  | succ n ih =>
    obtain ⟨v,e,p⟩ := w
    exact ⟨v,sub u v e,ih p⟩

theorem routing_result :
    (∀ u t, IsLeast {n | walk adj n u t} (hops u t)) ∧
    (∀ u t, u ≠ t → ∃ v, routing adj ambient t u v) ∧
    (∀ u t, walk (routing adj ambient t) (hops u t) u t) ∧
    (∀ u t n, walk (routing adj ambient t) n u t → n=hops u t) ∧
    (∀ u t v n, walk (routing adj ambient t) n u v → n≤hops u t) := by
  have existsMin : ∀ u t, u ≠ t → ∃ v, routing adj ambient t u v := by
    intro u t h
    obtain ⟨z,e⟩ := (step u t h).1
    exact ⟨z,h,e⟩
  have ready := (local_global adj ambient hops hops_zero existsMin).mp
    (fun u t v e => (step u t e.1).2 v e.2)
  exact ⟨fun u t => ⟨forgetWalk (fun a b (e : routing adj ambient t a b) => e.2.1)
    (ready.1 u t), fun _ w => lower w⟩,existsMin,ready⟩

theorem geometry :
    (∀ a u v : Vertex, ambient (a+u) (a+v)=ambient u v ∧
      (adj (a+u) (a+v) ↔ adj u v)) ∧ (∀ u v : Vertex, ∃ a : Vertex, a+u=v) ∧
    (∀ u (N : ℕ), ∃ v, adj u v ∧ (N:ℝ)<ambient u v) ∧
    (∀ u (N : ℕ), ∃ v, N<hops u v ∧ ambient u v<2) := by
  refine ⟨?_,fun u v => ⟨v-u,sub_add_cancel _ _⟩,?_,?_⟩
  · intro a u v
    simp [ambient,adj,gap,Prod.fst_add,Prod.snd_add]
  · intro u N
    let v : Vertex := (u.1+N+1,u.2)
    have g : gap u.1 v.1 = N+1 := by dsimp [v,gap]; omega
    refine ⟨v,Or.inl ⟨by dsimp [v]; omega,rfl⟩,?_⟩
    rw [ambient,g]
    have := (squash_bounds (gap u.2 v.2)).1
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  · intro u N
    let v : Vertex := (u.1,u.2+N+1)
    have g : gap u.2 v.2 = N+1 := by dsimp [v,gap]; omega
    refine ⟨v,?_,?_⟩
    · simp [hops,v] at g ⊢
      omega
    · rw [same u v rfl]
      exact (squash_bounds _).2

theorem infinitely_many (u : Vertex) : Set.Infinite {v | adj u v} := by
  intro fin
  obtain ⟨M,hM⟩ := (fin.image (ambient u)).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt M
  obtain ⟨v,hv,far⟩ := geometry.2.2.1 u N
  have contra := hM (Set.mem_image_of_mem (ambient u) hv)
  linarith

theorem adjacency_laws : (∀ u, ¬adj u u) ∧ (∀ u v, adj u v ↔ adj v u) := by
  constructor
  · intro u; simp [adj,gap]
  · intro u v; rw [adj,adj,gap_symm]; grind

end Greedy

open Greedy

theorem OMA.solution : type_of% @OMA.S_mo_285808.main :=
  ⟨fun _ => local_global,metric_laws,adjacency_laws,routing_result,infinitely_many,geometry⟩
