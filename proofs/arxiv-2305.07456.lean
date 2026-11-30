import OMAStatements.S_arxiv_2305_07456

open SimpleGraph

namespace OMA.S_arxiv_2305_07456

/-! The construction follows Albrechtsen and Hamann, *A coarse Halin grid
theorem with applications to one-ended groups*, Example 4.1. Each spine has
teeth of the same length. The ends of all teeth belong to a single clique. -/

structure Site where
  row : ℕ
  col : ℕ
  level : ℕ
  bound : level ≤ row + 1
  deriving DecidableEq

def topSite (j i : ℕ) : Site := ⟨j,i,j+1,le_rfl⟩
def baseSite (j i : ℕ) : Site := ⟨j,i,0,by omega⟩
def IsTop (v : Site) : Prop := v.level = v.row + 1

private theorem site_ext {u v : Site} (hr : u.row = v.row) (hc : u.col = v.col)
    (hl : u.level = v.level) : u = v := by
  cases u; cases v; simp_all

def CombAdj (u v : Site) : Prop :=
  u.row = v.row ∧
    ((u.col = v.col ∧ (u.level + 1 = v.level ∨ v.level + 1 = u.level)) ∨
     (u.level = 0 ∧ v.level = 0 ∧ (u.col + 1 = v.col ∨ v.col + 1 = u.col)))

def Comb : SimpleGraph Site where
  Adj := CombAdj
  symm := ⟨by
    intro u v h
    unfold CombAdj at *
    grind⟩
  loopless := ⟨by
    intro u h
    unfold CombAdj at h
    omega⟩

def Witness : SimpleGraph Site where
  Adj u v := Comb.Adj u v ∨ (IsTop u ∧ IsTop v ∧ u ≠ v)
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨hu,hv,hne⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hv,hu,hne.symm⟩⟩
  loopless := ⟨by
    intro u h
    exact h.elim (Comb.irrefl) (fun h => h.2.2 rfl)⟩

private theorem comb_le : Comb ≤ Witness := fun _ _ h => Or.inl h

private theorem base_adj (j i : ℕ) : Comb.Adj (baseSite j i) (baseSite j (i+1)) :=
  ⟨rfl,Or.inr ⟨rfl,rfl,Or.inl rfl⟩⟩

private theorem depth_near {u v : Site} (h : Witness.Adj u v) :
    u.row + 1 - u.level ≤ (v.row + 1 - v.level) + 1 := by
  rcases h with h | ⟨hu,hv,_⟩
  · change CombAdj u v at h
    unfold CombAdj at h
    omega
  · unfold IsTop at *
    omega

private theorem short_walk {u v : Site} (p : Witness.Walk u v)
    (h : p.length < u.row + 1 - u.level) :
    u.row = v.row ∧ u.col ≤ v.col + p.length ∧ v.col ≤ u.col + p.length := by
  induction p with
  | nil => simp
  | @cons u x v e q ih =>
    have hdepth := depth_near e
    have hq : q.length < x.row + 1 - x.level := by
      simp only [Walk.length_cons] at h
      omega
    obtain ⟨hr,hc₁,hc₂⟩ := ih hq
    simp only [Walk.length_cons]
    rcases e with e | ⟨he,_,_⟩
    · change CombAdj u x at e
      unfold CombAdj at e
      omega
    · unfold IsTop at he
      omega

private theorem Within.refl {V : Type} {G : SimpleGraph V} {S : Set V} {x : V}
    (hx : x ∈ S) : Within G S x x := ⟨.nil, by simpa⟩

private theorem Within.symm {V : Type} {G : SimpleGraph V} {S : Set V} {x y : V}
    (h : Within G S x y) : Within G S y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

private theorem Within.trans {V : Type} {G : SimpleGraph V} {S : Set V} {x y z : V}
    (h₁ : Within G S x y) (h₂ : Within G S y z) : Within G S x z := by
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  refine ⟨p.append q,?_⟩
  intro t ht
  exact ((Walk.mem_support_append_iff p q).mp ht).elim (hp t) (hq t)

private theorem Within.mono {V : Type} {G : SimpleGraph V} {S T : Set V} {x y : V}
    (h : Within G S x y) (hle : S ⊆ T) : Within G T x y :=
  ⟨h.choose,fun t ht => hle (h.choose_spec t ht)⟩

private theorem spine_interval (j lo hi : ℕ) {a b : ℕ}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    Within Witness {v | ∃ i, lo ≤ i ∧ i ≤ hi ∧ v = baseSite j i}
      (baseSite j a) (baseSite j b) := by
  have walkUp (o d : ℕ) (hlo : lo ≤ o) (h : o+d ≤ hi) :
      Within Witness {v | ∃ i, lo ≤ i ∧ i ≤ hi ∧ v = baseSite j i}
        (baseSite j o) (baseSite j (o+d)) := by
    induction d with
    | zero => exact Within.refl ⟨o,hlo,by omega,rfl⟩
    | succ d ih =>
      refine (ih (by omega)).trans ⟨.cons (comb_le (base_adj j (o+d))) .nil,?_⟩
      intro t ht
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨o+d,by omega,by omega,rfl⟩
      · exact ⟨o+d+1,by omega,by omega,rfl⟩
  by_cases hab : a ≤ b
  · have hw := walkUp a (b-a) ha.1 (by omega)
    rwa [show a + (b-a) = b by omega] at hw
  · have hw := walkUp b (a-b) hb.1 (by omega)
    rw [show b + (a-b) = a by omega] at hw
    exact hw.symm

private def rayPart (k : ℕ) (a : Sum Rays.Vertex Rays.Edge) : Set Site :=
  match a with
  | .inl (j,i) => { v | ∃ h, 3*k*i ≤ h ∧ h ≤ 3*k*i + k ∧ v = baseSite (k+j) h }
  | .inr (j,i) => { v | ∃ h, 3*k*i + k ≤ h ∧ h ≤ 3*k*(i+1) ∧ v = baseSite (k+j) h }

private theorem within_gap {k i j u v : ℕ} (hi : i < j)
    (hu : u ≤ 3*k*i + k) (hv : 3*k*j ≤ v) : u + k ≤ v := by
  have hm := Nat.mul_le_mul_left (3*k) (show i+1 ≤ j by omega)
  rw [Nat.mul_succ] at hm
  omega

private theorem separated_ray_parts {k : ℕ} (hk : 0 < k)
    (a b : Sum Rays.Vertex Rays.Edge) (hne : a ≠ b) (hni : ¬Rays.Incident a b)
    {x y : Site} (hx : x ∈ rayPart k a) (hy : y ∈ rayPart k b)
    (p : Witness.Walk x y) : k ≤ p.length := by
  by_contra! hl
  cases a with
  | inl va =>
    rcases va with ⟨r,i⟩
    cases b with
    | inl vb =>
      rcases vb with ⟨s,j⟩
      obtain ⟨u,hu₀,hu₁,rfl⟩ := hx
      obtain ⟨v,hv₀,hv₁,rfl⟩ := hy
      obtain ⟨hr,hc₀,hc₁⟩ := short_walk p (by change p.length < (k+r)+1-0; omega)
      change k+r = k+s at hr
      change u ≤ v + p.length at hc₀
      change v ≤ u + p.length at hc₁
      rcases lt_trichotomy i j with hij | rfl | hij
      · have := within_gap hij hu₁ hv₀
        omega
      · apply hne
        have : r = s := by omega
        subst s
        rfl
      · have := within_gap hij hv₁ hu₀
        omega
    | inr eb =>
      rcases eb with ⟨s,j⟩
      obtain ⟨u,hu₀,hu₁,rfl⟩ := hx
      obtain ⟨v,hv₀,hv₁,rfl⟩ := hy
      obtain ⟨hr,hc₀,hc₁⟩ := short_walk p (by change p.length < (k+r)+1-0; omega)
      change k+r = k+s at hr
      change u ≤ v + p.length at hc₀
      change v ≤ u + p.length at hc₁
      have hrs : r = s := by omega
      subst s
      have hn₀ : i ≠ j := by
        rintro rfl
        exact hni (Or.inl rfl)
      have hn₁ : i ≠ j+1 := by
        rintro rfl
        exact hni (Or.inr rfl)
      by_cases hij : i < j
      · have := within_gap hij hu₁ (show 3*k*j ≤ v by omega)
        omega
      · have hm := Nat.mul_le_mul_left (3*k) (show j+2 ≤ i by omega)
        rw [show j+2 = (j+1)+1 by omega, Nat.mul_succ] at hm
        omega
  | inr ea =>
    rcases ea with ⟨r,i⟩
    cases b with
    | inl vb =>
      rcases vb with ⟨s,j⟩
      obtain ⟨u,hu₀,hu₁,rfl⟩ := hx
      obtain ⟨v,hv₀,hv₁,rfl⟩ := hy
      obtain ⟨hr,hc₀,hc₁⟩ := short_walk p (by change p.length < (k+r)+1-0; omega)
      change k+r = k+s at hr
      change u ≤ v + p.length at hc₀
      change v ≤ u + p.length at hc₁
      have hrs : r = s := by omega
      subst s
      have hn₀ : j ≠ i := by
        rintro rfl
        exact hni (Or.inl rfl)
      have hn₁ : j ≠ i+1 := by
        rintro rfl
        exact hni (Or.inr rfl)
      by_cases hij : j < i
      · have := within_gap hij hv₁ (show 3*k*i ≤ u by omega)
        omega
      · have hm := Nat.mul_le_mul_left (3*k) (show i+2 ≤ j by omega)
        rw [show i+2 = (i+1)+1 by omega, Nat.mul_succ] at hm
        omega
    | inr eb =>
      rcases eb with ⟨s,j⟩
      obtain ⟨u,hu₀,hu₁,rfl⟩ := hx
      obtain ⟨v,hv₀,hv₁,rfl⟩ := hy
      obtain ⟨hr,hc₀,hc₁⟩ := short_walk p (by change p.length < (k+r)+1-0; omega)
      change k+r = k+s at hr
      change u ≤ v + p.length at hc₀
      change v ≤ u + p.length at hc₁
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hm := Nat.mul_le_mul_left (3*k) (show i+1 ≤ j by omega)
        omega
      · apply hne
        have : r = s := by omega
        subst s
        rfl
      · have hm := Nat.mul_le_mul_left (3*k) (show j+1 ≤ i by omega)
        omega

private theorem rays_minor : AsymptoticMinor Witness Rays := by
  intro k hk
  refine ⟨⟨rayPart k, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (⟨r,i⟩ | ⟨r,i⟩)
    · exact ⟨baseSite (k+r) (3*k*i),3*k*i,le_rfl,by omega,rfl⟩
    · refine ⟨baseSite (k+r) (3*k*i+k),3*k*i+k,le_rfl,?_,rfl⟩
      rw [Nat.mul_succ]
      omega
  · rintro (⟨r,i⟩ | ⟨r,i⟩) x y ⟨a,ha₀,ha₁,rfl⟩ ⟨b,hb₀,hb₁,rfl⟩
    · exact spine_interval _ _ _ ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩
    · exact spine_interval _ _ _ ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩
  · rintro ⟨r,i⟩
    refine ⟨baseSite (k+r) (3*k*i+k), ⟨3*k*i+k,le_rfl,?_,rfl⟩,
      ⟨3*k*i+k,by omega,le_rfl,rfl⟩⟩
    rw [Nat.mul_succ]
    omega
  · rintro ⟨r,i⟩
    refine ⟨baseSite (k+r) (3*k*(i+1)),⟨3*k*(i+1),?_,le_rfl,rfl⟩,
      ⟨3*k*(i+1),le_rfl,by change 3*k*(i+1) ≤ 3*k*(i+1)+k; omega,rfl⟩⟩
    rw [Nat.mul_succ]
    omega
  · intro a b hn hi x y hx hy p
    exact separated_ray_parts hk a b hn hi hx hy p


private theorem adjacent_within {V : Type} {G : SimpleGraph V} {S : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (h : G.Adj a b) : Within G S a b :=
  ⟨.cons h .nil, by
    intro t ht
    simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact ha
    · exact hb⟩

private theorem column_within_top (a : Site) :
    Within Witness {v | v.row = a.row ∧ v.col = a.col} a (topSite a.row a.col) := by
  have go (d : ℕ) (hd : a.level + d ≤ a.row + 1) :
      Within Witness {v | v.row = a.row ∧ v.col = a.col} a
        ⟨a.row,a.col,a.level+d,hd⟩ := by
    induction d with
    | zero =>
      have hh := Within.refl (G := Witness) (S := {v | v.row=a.row ∧ v.col=a.col})
        (x := a) ⟨rfl,rfl⟩
      convert hh using 1
      exact site_ext rfl rfl (by simp)
    | succ d ih =>
      have hp := ih (by omega)
      refine hp.trans (adjacent_within ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (Or.inl ?_))
      exact ⟨rfl,Or.inl ⟨rfl,Or.inl (by rfl)⟩⟩
  have hbound := a.bound
  have hp := go (a.row+1-a.level) (by omega)
  have htop : (⟨a.row,a.col,a.level+(a.row+1-a.level),by omega⟩ : Site) =
      topSite a.row a.col := site_ext rfl rfl (by have := a.bound; simp [topSite]; omega)
  rwa [htop] at hp

private theorem complement_connected {F : Finset Site} {a b : Site}
    (ha : ∀ v ∈ F, v.row ≠ a.row ∨ v.col ≠ a.col)
    (hb : ∀ v ∈ F, v.row ≠ b.row ∨ v.col ≠ b.col) :
    Within Witness (F : Set Site)ᶜ a b := by
  have subA : {v : Site | v.row = a.row ∧ v.col = a.col} ⊆ (F : Set Site)ᶜ := by
    intro v hv hn
    exact (ha v hn).elim (fun h => h hv.1) (fun h => h hv.2)
  have subB : {v : Site | v.row = b.row ∧ v.col = b.col} ⊆ (F : Set Site)ᶜ := by
    intro v hv hn
    exact (hb v hn).elim (fun h => h hv.1) (fun h => h hv.2)
  have h₁ := (column_within_top a).mono subA
  have h₂ := (column_within_top b).mono subB
  have hmid : Within Witness (F : Set Site)ᶜ (topSite a.row a.col) (topSite b.row b.col) := by
    by_cases heq : topSite a.row a.col = topSite b.row b.col
    · rw [← heq]
      exact Within.refl (subA ⟨rfl,rfl⟩)
    · exact adjacent_within (subA ⟨rfl,rfl⟩) (subB ⟨rfl,rfl⟩)
        (Or.inr ⟨rfl,rfl,heq⟩)
  exact h₁.trans (hmid.trans h₂.symm)

-- Outside the finitely many columns that meet the deleted vertices, all
-- vertices can reach the remaining clique.
private theorem one_end : OneEnded Witness := by
  have hc : Witness.Connected := by
    let _ : Nonempty Site := ⟨topSite 0 0⟩
    constructor
    intro a b
    have hw := complement_connected (F := ∅) (a := a) (b := b) (by simp) (by simp)
    exact ⟨hw.choose⟩
  let r : Ray Witness := ⟨baseSite 0, fun _ _ he => congrArg Site.col he,
    fun i => Or.inl (base_adj 0 i)⟩
  refine ⟨hc,⟨r⟩,?_⟩
  intro p q F N
  let M := F.sup fun v => max v.row v.col
  have hfinite : {v : Site | v.row ≤ M ∧ v.col ≤ M}.Finite := by
    have hf : Finite {v : Site | v.row ≤ M ∧ v.col ≤ M} := by
      apply Finite.of_injective (β := Fin (M+1) × Fin (M+1) × Fin (M+2))
        (f := fun v : {v : Site | v.row ≤ M ∧ v.col ≤ M} =>
          (⟨v.val.row,by have := v.prop.1; exact Nat.lt_succ_of_le this⟩,
           ⟨v.val.col,by have := v.prop.2; exact Nat.lt_succ_of_le this⟩,
           ⟨v.val.level,by have := v.val.bound; have := v.prop.1; omega⟩))
      intro a b he
      apply Subtype.ext
      exact site_ext (congrArg (fun x => x.1.val) he) (congrArg (fun x => x.2.1.val) he)
        (congrArg (fun x => x.2.2.val) he)
    exact Set.toFinite _
  have find_good (t : Ray Witness) : ∃ i ≥ N,
      ∀ v ∈ F, v.row ≠ (t.val i).row ∨ v.col ≠ (t.val i).col := by
    have hinj : Function.Injective (fun i => t.val (N+i)) := by
      intro i j h
      have := t.prop.1 h
      omega
    have hinf := Set.infinite_range_of_injective hinj
    obtain ⟨i,hw⟩ : ∃ i, t.val (N+i) ∉ {v : Site | v.row ≤ M ∧ v.col ≤ M} := by
      by_contra! hn
      exact hinf (hfinite.subset (by rintro _ ⟨i,rfl⟩; exact hn i))
    refine ⟨N+i,by omega,?_⟩
    intro v hv
    have hm : max v.row v.col ≤ M := Finset.le_sup (f := fun v : Site => max v.row v.col) hv
    by_contra! he
    apply hw
    show (t.val (N+i)).row ≤ M ∧ (t.val (N+i)).col ≤ M
    exact ⟨he.1 ▸ le_trans (le_max_left _ _) hm,he.2 ▸ le_trans (le_max_right _ _) hm⟩
  obtain ⟨i,hi,ha⟩ := find_good p
  obtain ⟨j,hj,hb⟩ := find_good q
  exact ⟨i,hi,j,hj,complement_connected ha hb⟩

open scoped Sym2

private theorem isBridge_of_cut {V : Type} {G : SimpleGraph V} {a b : V}
    (S : Set V) (ha : a ∉ S) (hb : b ∈ S)
    (unique : ∀ x y, x ∉ S → y ∈ S → G.Adj x y → s(x,y) = s(a,b)) :
    G.IsBridge s(a,b) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have h (u v : V) (q : (G.deleteEdges {s(a,b)}).Walk u v) : u ∉ S → v ∉ S := by
    induction q with
    | nil => exact id
    | @cons x y z e q ih =>
      intro hx
      apply ih
      intro hy
      have he := SimpleGraph.deleteEdges_adj.mp e
      exact he.2 (by simpa using unique x y hx hy he.1)
  exact h a b p ha hb

private theorem comb_acyclic : Comb.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  have forward {a b : Site}
      (h : a.row = b.row)
      (kind : (a.col = b.col ∧ a.level+1 = b.level) ∨
        (a.level=0 ∧ b.level=0 ∧ a.col+1=b.col)) :
      Comb.IsBridge s(a,b) := by
    rcases kind with ⟨hc,hl⟩ | ⟨ha,hb,hc⟩
    · apply isBridge_of_cut (S := { v : Site | v.row=b.row ∧ v.col=b.col ∧ b.level≤v.level })
      · intro hh
        have := hh.2.2
        omega
      · exact ⟨rfl,rfl,le_rfl⟩
      · intro x y hx hy he
        change CombAdj x y at he
        have hyr := hy.1
        have hyc := hy.2.1
        have hyl := hy.2.2
        rcases he with ⟨he,⟨hcol,hlev⟩ | ⟨hxz,hyz,hjp⟩⟩
        · have hxr := he.trans hyr
          have hxc := hcol.trans hyc
          have hxl : x.level < b.level := by
            by_contra! h'
            exact hx ⟨hxr,hxc,h'⟩
          have hx' : x = a := site_ext (hxr.trans h.symm) (hxc.trans hc.symm) (by omega)
          have hy' : y = b := site_ext hyr hyc (by omega)
          simp [hx',hy']
        · omega
    · apply isBridge_of_cut (S := { v : Site | v.row=b.row ∧ b.col≤v.col })
      · intro hh
        have := hh.2
        omega
      · exact ⟨rfl,le_rfl⟩
      · intro x y hx hy he
        change CombAdj x y at he
        have hyr := hy.1
        have hyc := hy.2
        have hxr := he.1.trans hyr
        have hxc : x.col < b.col := by
          by_contra! h'
          exact hx ⟨hxr,h'⟩
        rcases he.2 with ⟨hcol,_⟩ | ⟨hxz,hyz,hjp⟩
        · omega
        · have hx' : x = a := site_ext (hxr.trans h.symm) (by omega) (hxz.trans ha.symm)
          have hy' : y = b := site_ext hyr (by omega) (hyz.trans hb.symm)
          simp [hx',hy']
  intro a b h
  change CombAdj a b at h
  rcases h with ⟨hr,⟨hc,h₁|h₂⟩ | ⟨ha,hb,h₁|h₂⟩⟩
  · exact forward hr (Or.inl ⟨hc,h₁⟩)
  · rw [Sym2.eq_swap]
    exact forward hr.symm (Or.inl ⟨hc.symm,h₂⟩)
  · exact forward hr (Or.inr ⟨ha,hb,h₁⟩)
  · rw [Sym2.eq_swap]
    exact forward hr.symm (Or.inr ⟨hb,ha,h₂⟩)


private abbrev GridPart := Sum HalfGrid.Vertex HalfGrid.Edge
private def low (s : ℕ) : HalfGrid.Vertex := (s,0)
private def high (s : ℕ) : HalfGrid.Vertex := (s+1,1)
private def firstEdge (s : ℕ) (vertical : Bool) : HalfGrid.Edge := (!vertical,s,0)
private def secondEdge (s : ℕ) (vertical : Bool) : HalfGrid.Edge :=
  if vertical then (true,s,1) else (false,s+1,0)

private def innerArm (s : ℕ) (d : Bool) : List GridPart :=
  [.inr (firstEdge s d), .inl (HalfGrid.endVertex (firstEdge s d)), .inr (secondEdge s d)]

private def arm (s : ℕ) (d : Bool) : List GridPart :=
  .inl (low s) :: .inl (high s) :: innerArm s d

private def pieceCol (a : GridPart) : ℕ :=
  match a with
  | .inl v => v.1
  | .inr e => e.2.1

private theorem arm_column {s : ℕ} {d : Bool} {a : GridPart} (h : a ∈ arm s d) :
    s ≤ pieceCol a ∧ pieceCol a ≤ s + 1 := by
  cases d <;> simp [arm, innerArm] at h <;>
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [low,high,firstEdge,secondEdge,HalfGrid,pieceCol]

private theorem incident_cols {a b : GridPart} (h : HalfGrid.Incident a b) :
    pieceCol a ≤ pieceCol b + 1 ∧ pieceCol b ≤ pieceCol a + 1 := by
  rcases a with v | e <;> rcases b with w | f
  · exact False.elim h
  · rcases f with ⟨d,i,j⟩
    have hh : v = (i,j) ∨ v = (if d then (i+1,j) else (i,j+1)) := h
    cases d <;> rcases hh with rfl|rfl <;> simp [pieceCol]
    omega
  · rcases e with ⟨d,i,j⟩
    have hh : w = (i,j) ∨ w = (if d then (i+1,j) else (i,j+1)) := h
    cases d <;> rcases hh with rfl|rfl <;> simp [pieceCol]
    omega
  · exact False.elim h

private theorem inner_separated {s : ℕ} {a b : GridPart}
    (ha : a ∈ innerArm s false) (hb : b ∈ innerArm s true) :
    a ≠ b ∧ ¬HalfGrid.Incident a b := by
  simp [innerArm] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    simp [Pattern.Incident, firstEdge, secondEdge, HalfGrid, Prod.mk.injEq]
  all_goals
    intro he
    injection he
    all_goals simp_all

private def armSet (M : FatModel Witness HalfGrid 2) (s : ℕ) (d : Bool) : Set Site :=
  { x | ∃ a ∈ arm s d, x ∈ M.part a }

private theorem walk_arm (M : FatModel Witness HalfGrid 2) (s : ℕ) (d : Bool)
    {a b : Site} (ha : a ∈ M.part (.inl (low s))) (hb : b ∈ M.part (.inl (high s))) :
    Within Witness (armSet M s d) a b := by
  let e := firstEdge s d
  let f := secondEdge s d
  have he : HalfGrid.startVertex e = low s := by cases d <;> rfl
  have hf : HalfGrid.endVertex f = high s := by cases d <;> rfl
  have hm : HalfGrid.startVertex f = HalfGrid.endVertex e := by cases d <;> rfl
  obtain ⟨x,hxe,hxa⟩ := M.source e
  obtain ⟨y,hye,hym⟩ := M.target e
  obtain ⟨z,hzf,hzm⟩ := M.source f
  obtain ⟨w,hwf,hwb⟩ := M.target f
  rw [he] at hxa
  rw [hf] at hwb
  rw [hm] at hzm
  have lift {u v : Site} {p : GridPart} (hp : p ∈ arm s d)
      (hu : u ∈ M.part p) (hv : v ∈ M.part p) :
      Within Witness (armSet M s d) u v :=
    (M.connected p hu hv).mono fun _ hx => ⟨p,hp,hx⟩
  exact (lift (by simp [arm]) ha hxa).trans
    ((lift (by simp [arm,innerArm,e]) hxe hye).trans
    ((lift (by simp [arm,innerArm,e]) hym hzm).trans
    ((lift (by simp [arm,innerArm,f]) hzf hwf).trans
      (lift (by simp [arm]) hwb hb))))

-- Two disjoint unit squares of a fat model cannot both meet the same clique.
private theorem choose_square (M : FatModel Witness HalfGrid 2) :
    ∃ s : ℕ, ∀ d a, a ∈ arm s d → ∀ x ∈ M.part a, ¬IsTop x := by
  by_cases h₀ : ∀ d a, a ∈ arm 0 d → ∀ x ∈ M.part a, ¬IsTop x
  · exact ⟨0,h₀⟩
  by_cases h₃ : ∀ d a, a ∈ arm 3 d → ∀ x ∈ M.part a, ¬IsTop x
  · exact ⟨3,h₃⟩
  push Not at h₀ h₃
  obtain ⟨d,a,ha,x,hxa,hx⟩ := h₀
  obtain ⟨e,b,hb,y,hyb,hy⟩ := h₃
  have ha' := arm_column ha
  have hb' := arm_column hb
  have hneq : a ≠ b := by
    rintro rfl
    omega
  have hinc : ¬HalfGrid.Incident a b := by
    intro hi
    have hc := incident_cols hi
    omega
  exfalso
  by_cases hxy : x = y
  · subst y
    have contra := M.separated a b hneq hinc hxa hyb .nil
    simp at contra
  · let p : Witness.Walk x y := .cons (Or.inr ⟨hx,hy,hxy⟩) .nil
    have contra := M.separated a b hneq hinc hxa hyb p
    change 2 ≤ 1 at contra
    omega

private theorem comb_walk {a b : Site} (p : Witness.Walk a b)
    (h : ∀ x ∈ p.support, ¬IsTop x) :
    ∃ q : Comb.Walk a b, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons a c b e p ih =>
    obtain ⟨q,hq⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he : Comb.Adj a c := by
      rcases e with h₀ | h₁
      · exact h₀
      · exact (h a (List.Mem.head _) h₁.1).elim
    exact ⟨.cons he q, by simp [hq]⟩

-- In the chosen square, the two arms would give distinct paths in a forest.
private theorem no_grid : ¬Nonempty (FatModel Witness HalfGrid 2) := by
  classical
  rintro ⟨M⟩
  obtain ⟨s,hs⟩ := choose_square M
  obtain ⟨a,ha⟩ := M.nonempty (.inl (low s))
  obtain ⟨b,hb⟩ := M.nonempty (.inl (high s))
  have avoided (d : Bool) (x : Site) (hx : x ∈ armSet M s d) : ¬IsTop x := by
    obtain ⟨p,hp,hxp⟩ := hx
    exact hs d p hp x hxp
  obtain ⟨p,hp⟩ := walk_arm M s false ha hb
  obtain ⟨q,hq⟩ := walk_arm M s true ha hb
  obtain ⟨pc,hpc⟩ := comb_walk p (fun x hx => avoided false x (hp x hx))
  obtain ⟨qc,hqc⟩ := comb_walk q (fun x hx => avoided true x (hq x hx))
  have pathEq : pc.toPath = qc.toPath := (comb_acyclic.subsingleton_path a b).elim _ _
  let A := M.part (.inl (low s))
  let B := M.part (.inl (high s))
  have intersection (x : Site) (hp : x ∈ armSet M s false) (hq : x ∈ armSet M s true) :
      x ∈ A ∨ x ∈ B := by
    obtain ⟨i,hi,hxi⟩ := hp
    obtain ⟨j,hj,hxj⟩ := hq
    simp only [arm,List.mem_cons] at hi hj
    rcases hi with rfl|rfl|hi
    · exact Or.inl hxi
    · exact Or.inr hxi
    rcases hj with rfl|rfl|hj
    · exact Or.inl hxj
    · exact Or.inr hxj
    obtain ⟨hne,hinc⟩ := inner_separated hi hj
    have hab := M.separated i j hne hinc hxi hxj .nil
    simp at hab
  have hsep {u v : Site} (hu : u ∈ A) (hv : v ∈ B) (w : Witness.Walk u v) :
      2 ≤ w.length :=
    M.separated (.inl (low s)) (.inl (high s))
      (by
        intro he
        have he' := congrArg (fun v : HalfGrid.Vertex => v.2) (Sum.inl.inj he)
        change (0 : ℕ) = 1 at he'
        omega)
      (by simp [Pattern.Incident]) hu hv w
  have walk_stays {u v : Site} (w : Comb.Walk u v)
      (h : ∀ x ∈ w.support, x ∈ A ∨ x ∈ B) (hu : u ∈ A) : v ∈ A := by
    induction w with
    | nil => exact hu
    | @cons u x v e w ih =>
      apply ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      rcases h x (List.mem_cons_of_mem _ w.start_mem_support) with ha' | hb'
      · exact ha'
      · have := hsep hu hb' (.cons (comb_le e) .nil)
        simp at this
  have hba : b ∈ A := by
    apply walk_stays (pc.toPath : Comb.Walk a b) ?_ ha
    intro x hx
    have hc := pc.support_toPath_subset_support hx
    have hd : x ∈ (qc.toPath : Comb.Walk a b).support := by rwa [← pathEq]
    have hd' := qc.support_toPath_subset_support hd
    exact intersection x (hp x (hpc ▸ hc)) (hq x (hqc ▸ hd'))
  have hz := hsep hba hb .nil
  simp at hz

end OMA.S_arxiv_2305_07456

open OMA.S_arxiv_2305_07456 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_07456.main) := by
  intro h
  exact no_grid (h Site Witness one_end rays_minor 2 (by decide))
