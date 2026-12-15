-- trureturing-ref: 47e078ebe06494c338b834320ab1e9f79e911982
import Target
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit

open D5.S3.Combinatorics.Graph.BalancedDoubleStars
open Filter SimpleGraph Topology

private theorem hasCopy_iff_preserves_edges {a n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 3)) :
    HasCopy a χ ↔
      ∃ (c : Fin 3) (f : (Bool ⊕ (Fin a ⊕ Fin a)) ↪ Fin n),
        let G : SimpleGraph (Fin n) := (χ.labelGraph c)ᶜ
        G.Adj (f (.inl false)) (f (.inl true)) ∧
        (∀ i : Fin a, G.Adj (f (.inl false)) (f (.inr (.inl i)))) ∧
        (∀ i : Fin a, G.Adj (f (.inl true)) (f (.inr (.inr i)))) := by
  constructor
  · rintro ⟨c, f, hf⟩
    have preserves := map_le_iff_le_comap.mp hf
    refine ⟨c, f, ?_, ?_, ?_⟩
    · exact preserves (show (doubleStar a).Adj (.inl false) (.inl true) from Bool.false_ne_true)
    · intro i
      exact preserves (show (doubleStar a).Adj (.inl false) (.inr (.inl i)) from rfl)
    · intro i
      exact preserves (show (doubleStar a).Adj (.inl true) (.inr (.inr i)) from rfl)
  · rintro ⟨c, f, center, left, right⟩
    refine ⟨c, f, map_le_iff_le_comap.mpr ?_⟩
    intro u v adjacent
    rcases u with (b | (i | i)) <;> rcases v with (d | (j | j))
    · cases b <;> cases d
      · exact (adjacent rfl).elim
      · exact center
      · exact center.symm
      · exact (adjacent rfl).elim
    · have hb : b = false := adjacent
      subst b
      exact left j
    · have hb : b = true := adjacent
      subst b
      exact right j
    · have hd : d = false := adjacent
      subst d
      exact (left i).symm
    · exact adjacent.elim
    · exact adjacent.elim
    · have hd : d = true := adjacent
      subst d
      exact (right i).symm
    · exact adjacent.elim
    · exact adjacent.elim

theorem wishpool_solution : wishpool_target_prop := by
  let ratios : Set ℝ :=
    (fun m : ℕ => (↑(ramsey (m - 1) - 1) : ℝ) / (m : ℝ)) '' Set.Ici 2
  have converges : Tendsto (fun a : ℕ => (ramsey a : ℝ) / (a : ℝ)) atTop
      (𝓝 (sSup ratios)) :=
    ramsey_ratio_tendsto
  unfold wishpool_target_prop
  refine ⟨ramsey, ?_, converges, ?_⟩
  · intro a _ha
    constructor
    · intro χ
      exact (hasCopy_iff_preserves_edges χ).mp (ramsey_le_iff_forces.mp le_rfl χ)
    · intro n hn
      exact ramsey_le_iff_forces.mpr (fun χ => (hasCopy_iff_preserves_edges χ).mpr (hn χ))
  · change (2 : ℝ) ≤ sSup ratios ∧ sSup ratios ≤ 3
    constructor
    · by_contra! tooSmall
      have lowerBound : ∀ᶠ a : ℕ in atTop, (2 : ℝ) ≤ (ramsey a : ℝ) / (a : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with a ha
        have positive : (0 : ℝ) < (a : ℝ) := by
          exact_mod_cast (show 0 < a by omega)
        exact (le_div_iff₀ positive).mpr (by
          have spanning := spanning_order_le_ramsey a
          exact_mod_cast (show 2 * a ≤ ramsey a by omega))
      have upperEventually := (tendsto_order.mp converges).2 2 tooSmall
      obtain ⟨a, ha⟩ := (lowerBound.and upperEventually).exists
      exact (not_lt_of_ge ha.1) ha.2
    · have nonempty : ratios.Nonempty :=
        ⟨_, 2, Set.mem_Ici.mpr le_rfl, rfl⟩
      apply csSup_le nonempty
      rintro _ ⟨m, hm, rfl⟩
      have hm' : 2 ≤ m := Set.mem_Ici.mp hm
      have positive : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast (show 0 < m by omega)
      apply (div_le_iff₀ positive).mpr
      have linear := ramsey_le_linear (m - 1)
      exact_mod_cast (show ramsey (m - 1) - 1 ≤ 3 * m by omega)
