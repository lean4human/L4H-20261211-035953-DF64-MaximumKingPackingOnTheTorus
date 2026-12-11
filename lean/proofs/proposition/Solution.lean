import Target

open Filter Topology

private def torusShift (x : Fin n) (a : Fin 2) : Fin n :=
  ⟨(x.val + a.val) % n, Nat.mod_lt _ (Fin.pos x)⟩

private theorem torusShift_val (x : Fin n) (a : Fin 2) :
    (torusShift x a).val = if x.val + a.val = n then 0 else x.val + a.val := by
  change (x.val + a.val) % n = _
  split
  · rename_i h
    rw [h, Nat.mod_self]
  · rename_i h
    exact Nat.mod_eq_of_lt (by omega)

private theorem collision {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (a b : Fin 2)
    (h : torusShift x a = torusShift y b) : cycClose n x y := by
  have he := congrArg Fin.val h
  rw [torusShift_val, torusShift_val] at he
  unfold cycClose
  split at he <;> split at he <;> omega

private theorem torusShift_injective {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    Function.Injective (torusShift x) := by
  intro a b h
  have he := congrArg Fin.val h
  rw [torusShift_val, torusShift_val] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

private theorem indepMem {n : ℕ} {S : Finset (Fin n × Fin n)} :
    S ∈ torusIndepSets n ↔ ∀ p ∈ S, ∀ q ∈ S, ¬ torusAdj n p q := by
  simp [torusIndepSets]

private theorem packingUpper {n : ℕ} (hn : 3 ≤ n) :
    4 * alpha n ≤ n ^ 2 := by
  suffices h : alpha n ≤ n ^ 2 / 4 by omega
  unfold alpha
  apply Finset.sup_le_iff.mpr
  intro S hS
  let square : S × (Fin 2 × Fin 2) → Fin n × Fin n := fun t =>
    (torusShift t.1.val.1 t.2.1, torusShift t.1.val.2 t.2.2)
  have hinj : Function.Injective square := by
    rintro ⟨⟨p, hp⟩, a⟩ ⟨⟨q, hq⟩, b⟩ he
    have h₁ : torusShift p.1 a.1 = torusShift q.1 b.1 := congrArg Prod.fst he
    have h₂ : torusShift p.2 a.2 = torusShift q.2 b.2 := congrArg Prod.snd he
    have hpq : p = q := by
      by_contra hne
      exact indepMem.mp hS p hp q hq
        ⟨hne, collision hn _ _ _ _ h₁, collision hn _ _ _ _ h₂⟩
    subst q
    have hab := Prod.ext (torusShift_injective hn p.1 h₁) (torusShift_injective hn p.2 h₂)
    subst b
    rfl
  have hc := Fintype.card_le_of_injective square hinj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
  rw [pow_two]
  omega

private def evenCoord (n : ℕ) (x : Fin (n / 2)) : Fin n :=
  ⟨2 * x.val, by omega⟩

private theorem even_close {n : ℕ} {x y : Fin (n / 2)}
    (h : cycClose n (evenCoord n x) (evenCoord n y)) : x = y := by
  apply Fin.ext
  change 2 * x.val = 2 * y.val ∨ 2 * x.val + 1 = 2 * y.val ∨
    2 * y.val + 1 = 2 * x.val ∨
    (2 * x.val + 1 = n ∧ 2 * y.val = 0) ∨
    (2 * y.val + 1 = n ∧ 2 * x.val = 0) at h
  omega

private theorem packingLower (n : ℕ) : (n / 2) ^ 2 ≤ alpha n := by
  let e : Fin (n / 2) × Fin (n / 2) ↪ Fin n × Fin n :=
    ⟨fun p => (evenCoord n p.1, evenCoord n p.2), by
      intro p q h
      apply Prod.ext
      · apply even_close
        exact Or.inl (congrArg (fun z : Fin n × Fin n => z.1.val) h)
      · apply even_close
        exact Or.inl (congrArg (fun z : Fin n × Fin n => z.2.val) h)⟩
  let S := Finset.univ.map e
  have hS : S ∈ torusIndepSets n := by
    apply indepMem.mpr
    intro p hp q hq hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    have hij := Prod.ext (even_close hadj.2.1) (even_close hadj.2.2)
    exact hadj.1 (congrArg e hij)
  have hc : S.card = (n / 2) ^ 2 := by
    simp [S, pow_two]
  rw [← hc]
  exact Finset.le_sup hS

private theorem packingDensity :
    Tendsto (fun n : ℕ => (alpha n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4)) := by
  have hInv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => (1 / 4 : ℝ) - 1 / n) atTop (𝓝 (1 / 4)) := by
    simpa using tendsto_const_nhds.sub hInv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hc : ((n / 2 : ℕ) : ℝ) ^ 2 ≤ (alpha n : ℝ) := by exact_mod_cast packingLower n
    have hb : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have hk : 0 ≤ ((n / 2 : ℕ) : ℝ) := by positivity
    have hprod := mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 + (n : ℝ) by positivity)
    have hb' : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
    have he : (1 / 4 - 1 / (n : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 4 - n := by
      field_simp
    apply (le_div_iff₀ (pow_pos hn₀ 2)).2
    rw [he]
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [hc, hprod, hb', hn₁]
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hu : 4 * (alpha n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast packingUpper hn
    apply (div_le_iff₀ (pow_pos hn₀ 2)).2
    linarith

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n hn => ⟨packingLower n, by have h := packingUpper hn; omega⟩,
    ?_, packingDensity⟩
  intro n hn he
  have hu := packingUpper (show 3 ≤ n by omega)
  have hl := packingLower n
  have hn' : n = 2 * (n / 2) := by obtain ⟨k, hk⟩ := he; omega
  have hsq : n ^ 2 = 4 * (n / 2) ^ 2 := by
    conv_lhs => rw [hn']
    ring
  rw [hsq] at hu ⊢
  omega
