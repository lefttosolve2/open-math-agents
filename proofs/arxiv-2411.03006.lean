import OMAStatements.S_arxiv_2411_03006

/-!
Independent direct proof of the unique maximizer property of Minkowski sums.
Source: Christoph Hertrich and Georg Loho, Neural Networks and (Virtual)
Extended Formulations, Proposition 4.3, arXiv:2411.03006;
SIAM Journal on Mathematics of Data Science 8(4) (2026), 1350--1369,
DOI 10.1137/25M180130X (refereed).
Exact statement formalization: @marcusbuffett, PR #90624.
This is a formalization of a known elementary proposition.
-/

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_03006.main := by
  intro d P Q R _ _ _ hPQ c xR hxR hmax huniq
  have hx : xR ∈ P+Q := by rw [hPQ]; exact hxR
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp hx
  have hmem (p' : Fin d → ℝ) (hp' : p' ∈ P) (q' : Fin d → ℝ) (hq' : q' ∈ Q) :
      p'+q' ∈ R := by
    rw [← hPQ]
    exact Set.mem_add.mpr ⟨p',hp',q',hq',rfl⟩
  have hP : IsMaxOn c P p := by
    intro z hz
    change c z ≤ c p
    have h : c (z+q) ≤ c xR := hmax (hmem z hz q hq)
    rw [← hpq, map_add, map_add] at h
    linarith
  have hQ : IsMaxOn c Q q := by
    intro z hz
    change c z ≤ c q
    have h : c (p+z) ≤ c xR := hmax (hmem p hp z hz)
    rw [← hpq, map_add, map_add] at h
    linarith
  refine ⟨p,hp,q,hq,hP,hQ,?_,?_,?_⟩
  · intro z hz hzm
    have hc : c z = c p := le_antisymm (hP hz) (hzm hp)
    have hzR : IsMaxOn c R (z+q) := by
      intro t ht
      have h := hmax ht
      rw [← hpq, map_add] at h
      simpa only [map_add, hc] using h
    have he := huniq (z+q) (hmem z hz q hq) hzR
    exact add_right_cancel (he.trans hpq.symm)
  · intro z hz hzm
    have hc : c z = c q := le_antisymm (hQ hz) (hzm hq)
    have hzR : IsMaxOn c R (p+z) := by
      intro t ht
      have h := hmax ht
      rw [← hpq, map_add] at h
      simpa only [map_add, hc] using h
    have he := huniq (p+z) (hmem p hp z hz) hzR
    exact add_left_cancel (he.trans hpq.symm)
  · exact (eq_sub_iff_add_eq).mpr hpq
