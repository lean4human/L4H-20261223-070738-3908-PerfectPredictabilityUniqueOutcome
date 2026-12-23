import Mathlib
import Target

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro Ω _ _ p hp
  classical
  constructor
  · intro h
    have he : ∃ a, p a = 1 := by
      by_contra! hn
      have hz (s : Ω) : p s = 0 := (h s).resolve_right (hn s)
      have hsum := hp.2
      simp [hz] at hsum
    obtain ⟨a,ha⟩ := he
    refine ⟨a,ha,?_⟩
    intro b hb
    rcases h b with hzero|hone
    · exact hzero
    · have hsub : ({a,b} : Finset Ω) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hp.1 s)
      rw [Finset.sum_pair hb.symm,ha,hone,hp.2] at hle
      norm_num at hle
  · rintro ⟨a,ha,hn⟩ b
    by_cases h : b=a
    · exact Or.inr (h.symm ▸ ha)
    · exact Or.inl (hn b h)
