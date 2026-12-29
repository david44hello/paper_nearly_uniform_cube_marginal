-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.LevelData
public import CubeMarginal.Core.TvBasic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private lemma levelLimit_open (d : ℕ) : IsOpen (openCube d) := by
  have he : openCube d = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by
    ext x
    simp [openCube]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

private lemma levelLimit_cube (d : ℕ) : IsCompact (cube d) := by
  have he : cube d = Set.pi univ (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · intro hx i _
      exact abs_le.mp (hx i)
    · intro hx i
      exact abs_le.mpr (hx i (mem_univ _))
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma levelLimit_integrable {d k : ℕ} {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) : Integrable p := by
  by_contra hn
  have hm := hp.mass
  rw [integral_undef hn] at hm
  exact zero_ne_one hm

private def levelLimit_cut {d k : ℕ} (p : Vec d × Vec k → ℝ) (t : ℝ)
    (z : Vec d × Vec k) : ℝ :=
  (openCube d ×ˢ (univ : Set (Vec k))).indicator
    (fun w => p (t • w.1, w.2)) z

private lemma levelLimit_cut_mem {d k : ℕ} (p : Vec d × Vec k → ℝ) (t : ℝ)
    (z : Vec d × Vec k) (hx : z.1 ∈ openCube d) :
    levelLimit_cut p t z = p (t • z.1, z.2) := by
  have hz : z ∈ openCube d ×ˢ (univ : Set (Vec k)) := ⟨hx, mem_univ _⟩
  unfold levelLimit_cut
  rw [Set.indicator_of_mem hz]

private lemma levelLimit_raw_mem {d k : ℕ} {K : Set (Vec d × Vec k)}
    (V : Vec d → ℝ) {z : Vec d × Vec k} (hk : z ∈ K) (hx : z.1 ∈ openCube d) :
    rawWeight K V z = Real.exp (-V z.1) := by
  have hz : z ∈ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d} := ⟨hk, hx⟩
  unfold rawWeight
  rw [Set.indicator_of_mem hz]

private lemma levelLimit_raw_notMem {d k : ℕ} {K : Set (Vec d × Vec k)}
    (V : Vec d → ℝ) {z : Vec d × Vec k} (hk : z ∉ K) :
    rawWeight K V z = 0 := by
  have hz : z ∉ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d} :=
    fun h => hk h.1
  unfold rawWeight
  rw [Set.indicator_of_notMem hz]

private lemma levelLimit_restrict {d k : ℕ} (p : Vec d × Vec k → ℝ) (t : ℝ) :
    restrictBase t p =
      fun z => levelLimit_cut p t z / ∫ w, levelLimit_cut p t w := by
  funext z
  unfold restrictBase levelLimit_cut
  rw [integral_indicator ((levelLimit_open d).measurableSet.prod MeasurableSet.univ)]

private lemma levelLimit_smul_mem {d : ℕ} {x : Vec d} (hx : x ∈ openCube d)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : t • x ∈ openCube d := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  calc
    t * |x i| ≤ 1 * |x i| := mul_le_mul_of_nonneg_right ht'.le (abs_nonneg _)
    _ < 1 := by simpa using hx i

private lemma levelLimit_cancel (a b c : ℝ) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

private lemma levelLimit_eq {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    (hp : EvenLogConcaveDensity (weighted K V)) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    restrictBase t (weighted K V) = weighted (shrink t K) (fun x => V (t • x)) := by
  have hn : (∫ w, rawWeight K V w) ≠ 0 := by
    intro he
    have hm := hp.mass
    simp [weighted, he] at hm
  have hcut : levelLimit_cut (weighted K V) t =
      fun z => rawWeight (shrink t K) (fun x => V (t • x)) z /
        ∫ w, rawWeight K V w := by
    funext z
    by_cases hx : z.1 ∈ openCube d
    · have hcx : z.1 ∈ cube d := fun i => (hx i).le
      have htx := levelLimit_smul_mem hx ht ht'
      rw [levelLimit_cut_mem _ t z hx]
      unfold weighted
      by_cases hk : (t • z.1, z.2) ∈ K
      · have hsk : z ∈ shrink t K := ⟨hcx, hk⟩
        rw [levelLimit_raw_mem V hk htx,
          levelLimit_raw_mem (fun x => V (t • x)) hsk hx]
      · have hsk : z ∉ shrink t K := fun hz => hk hz.2
        rw [levelLimit_raw_notMem V hk,
          levelLimit_raw_notMem (fun x => V (t • x)) hsk]
    · simp [levelLimit_cut, weighted, rawWeight, shrink, Set.indicator, hx]
  rw [levelLimit_restrict, hcut, integral_div]
  funext z
  exact levelLimit_cancel _ _ _ hn

private def levelLimit_control {d k : ℕ} (p : Vec d × Vec k → ℝ)
    (u : ℝ → Vec d × Vec k → ℝ) : Prop :=
  Measurable p ∧
    (∀ t, Measurable (u t)) ∧
    (∀ᵐ z, Tendsto (fun t => u t z) (𝓝[<] (1 : ℝ)) (𝓝 (p z))) ∧
    ∃ S : Set (Vec d × Vec k), IsCompact S ∧ ∃ M : ℝ,
      (∀ z, |p z| ≤ M ∧ (z ∉ S → p z = 0)) ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ z, |u t z| ≤ M ∧ (z ∉ S → u t z = 0)

set_option maxHeartbeats 800000 in
private lemma levelLimit_integral {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u)
    {a b : ℝ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₀))
    (hb : Tendsto b (𝓝[<] (1 : ℝ)) (𝓝 b₀))
    (G : (Vec d × Vec k) × ℝ × ℝ × ℝ × ℝ → ℝ)
    (hc : Continuous G) (hzero : ∀ z r s, G (z, 0, 0, r, s) = 0) :
    Tendsto (fun t => ∫ z, G (z, u t z, p z, a t, b t)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ z, G (z, p z, p z, a₀, b₀))) := by
  obtain ⟨hp, hm, hl, S, hS, M, hpM, huM⟩ := hu
  let D := S ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ
    (Icc (a₀ - 1) (a₀ + 1) ×ˢ Icc (b₀ - 1) (b₀ + 1))))
  have hD : IsCompact D :=
    hS.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
  have ha' : ∀ᶠ t in 𝓝[<] (1 : ℝ), a t ∈ Icc (a₀ - 1) (a₀ + 1) :=
    ha.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hb' : ∀ᶠ t in 𝓝[<] (1 : ℝ), b t ∈ Icc (b₀ - 1) (b₀ + 1) :=
    hb.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hi : IntegrableOn (fun _ : Vec d × Vec k => C) S :=
    continuous_const.continuousOn.integrableOn_compact hS
  have hbound : Integrable (S.indicator (fun _ => C)) :=
    (integrable_indicator_iff hS.measurableSet).mpr hi
  refine tendsto_integral_filter_of_dominated_convergence
    (S.indicator (fun _ => C)) ?_ ?_ hbound ?_
  · filter_upwards with t
    have hmeas : Measurable (fun z => (z, u t z, p z, a t, b t)) :=
      measurable_id.prodMk ((hm t).prodMk (hp.prodMk
        (measurable_const.prodMk measurable_const)))
    exact (hc.measurable.comp hmeas).aestronglyMeasurable
  · filter_upwards [huM, ha', hb'] with t ht hat hbt
    filter_upwards with z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact hC (z, u t z, p z, a t, b t)
        ⟨hz, abs_le.mp (ht z).1, abs_le.mp (hpM z).1, hat, hbt⟩
    · rw [Set.indicator_of_notMem hz, (ht z).2 hz, (hpM z).2 hz, hzero, norm_zero]
      <;> exact le_rfl
  · filter_upwards [hl] with z hz
    have hprod : Tendsto (fun t => (z, u t z, p z, a t, b t))
        (𝓝[<] (1 : ℝ)) (𝓝 (z, p z, p z, a₀, b₀)) :=
      tendsto_const_nhds.prodMk_nhds
        (hz.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (ha.prodMk_nhds hb)))
    exact (hc.tendsto _).comp hprod

private lemma levelLimit_normalize {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u)
    (hmass : (∫ z, p z) = 1) :
    levelLimit_control p (fun t z => u t z / ∫ w, u t w) := by
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds
  have hm : Tendsto (fun t => ∫ w, u t w) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hlim := levelLimit_integral hu hz hz (fun w => w.2.1)
      (by fun_prop) (by simp)
    simpa only [hmass] using hlim
  obtain ⟨hp, hmeas, hl, S, hS, M, hpM, huM⟩ := hu
  have hM : 0 ≤ M := (abs_nonneg _).trans (hpM 0).1
  refine ⟨hp, fun t => (hmeas t).div_const _, ?_, S, hS, 2 * M, ?_, ?_⟩
  · filter_upwards [hl] with z h
    have hg := h.div hm one_ne_zero
    rw [div_one] at hg
    refine hg.congr' ?_
    filter_upwards with t
    rfl
  · intro z
    exact ⟨(hpM z).1.trans (by linarith), (hpM z).2⟩
  · have hhalf : ∀ᶠ t in 𝓝[<] (1 : ℝ), (1 : ℝ) / 2 < ∫ w, u t w :=
      hm.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
    filter_upwards [huM, hhalf] with t ht ht'
    intro z
    have hden : (1 : ℝ) / 2 < |∫ w, u t w| := ht'.trans_le (le_abs_self _)
    refine ⟨?_, ?_⟩
    · rw [abs_div, div_le_iff₀ (by linarith : 0 < |∫ w, u t w|)]
      exact (ht z).1.trans (by nlinarith [mul_le_mul_of_nonneg_left hden.le hM])
    · intro hnot
      rw [(ht z).2 hnot, zero_div]

set_option maxHeartbeats 800000 in
private lemma levelLimit_frontier {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : ConvexBody K) :
    (volume : Measure (Vec d × Vec k)) (frontier K) = 0 := by
  let f := LogConcaveEntropy278.split d k
  have hext {u v : Vec d × Vec k}
      (huv : ∀ i, jointCoord u i = jointCoord v i) : u = v := by
    apply Prod.ext
    · funext i
      exact huv (.inl i)
    · funext i
      exact huv (.inr i)
  have hc (x : Vec (d + k)) (i : Fin d ⊕ Fin k) :
      jointCoord (f x) i = x (finSumFinEquiv i) :=
    LogConcaveEntropy278.split_coord x i
  let e : Vec (d + k) ≃ₗ[ℝ] (Vec d × Vec k) :=
    { f.toEquiv with
      map_add' := by
        intro x y
        apply hext
        intro i
        change jointCoord (f (x + y)) i = jointCoord (f x + f y) i
        rw [hc, Pi.add_apply, ← hc x i, ← hc y i]
        cases i <;> rfl
      map_smul' := by
        intro c x
        apply hext
        intro i
        change jointCoord (f (c • x)) i = jointCoord (c • f x) i
        rw [hc, Pi.smul_apply, ← hc x i]
        cases i <;> rfl }
  have hpre : Convex ℝ (e ⁻¹' K) := by
    intro x hx y hy a b ha hb hab
    change e x ∈ K at hx
    change e y ∈ K at hy
    change e (a • x + b • y) ∈ K
    rw [map_add, map_smul, map_smul]
    exact hK.convex hx hy ha hb hab
  have hz : (volume : Measure (Vec (d + k))) (frontier (e ⁻¹' K)) = 0 :=
    hpre.addHaar_frontier (μ := (volume : Measure (Vec (d + k))))
  change ((volume : Measure (Vec d)).prod (volume : Measure (Vec k))) (frontier K) = 0
  rw [← (LogConcaveEntropy278.split_preserving d k).map_eq,
    Measure.map_apply (LogConcaveEntropy278.split d k).measurable
      isClosed_frontier.measurableSet]
  refine measure_mono_null ?_ hz
  intro x hx
  change e x ∈ frontier K at hx
  refine ⟨subset_closure ?_, ?_⟩
  · change e x ∈ K
    have hm : e x ∈ closure K := hx.1
    rwa [hK.compact.isClosed.closure_eq] at hm
  · intro hxi
    apply hx.2
    have hopen : IsOpen (e '' interior (e ⁻¹' K)) :=
      e.toContinuousLinearEquiv.toHomeomorph.isOpenMap
        (interior (e ⁻¹' K)) isOpen_interior
    have hsub : e '' interior (e ⁻¹' K) ⊆ K := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y ∈ e ⁻¹' K := interior_subset hy
      exact hy'
    exact interior_maximal hsub hopen ⟨x, hxi, rfl⟩

set_option maxHeartbeats 800000 in
private lemma levelLimit_cut_lim {d k : ℕ} {K : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (h : BodyData K V) :
    ∀ᵐ z, Tendsto (fun t => levelLimit_cut (weighted K V) t z)
      (𝓝[<] (1 : ℝ)) (𝓝 (weighted K V z)) := by
  have hnull : (volume : Measure (Vec d × Vec k)) (frontier K) = 0 :=
    levelLimit_frontier h.body
  have hae : ∀ᵐ z : Vec d × Vec k, z ∉ frontier K := by
    rw [ae_iff]
    simpa using hnull
  have hV : ContinuousOn V (openCube d) :=
    h.convex.continuousOn (levelLimit_open d)
  filter_upwards [hae] with z hz
  by_cases hx : z.1 ∈ openCube d
  · have h1 : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have htx : Tendsto (fun t : ℝ => t • z.1) (𝓝[<] 1) (𝓝 z.1) := by
      have hx0 : Tendsto (fun _ : ℝ => z.1) (𝓝[<] 1) (𝓝 z.1) :=
        tendsto_const_nhds
      have hs := h1.smul hx0
      rw [one_smul] at hs
      exact hs
    have htz : Tendsto (fun t : ℝ => (t • z.1, z.2)) (𝓝[<] 1) (𝓝 z) :=
      htx.prodMk_nhds tendsto_const_nhds
    have hevent : ∀ᶠ t in 𝓝[<] (1 : ℝ), t • z.1 ∈ openCube d :=
      htx.eventually ((levelLimit_open d).mem_nhds hx)
    by_cases hk : z ∈ K
    · have hint : z ∈ interior K := by
        by_contra hn
        exact hz ⟨subset_closure hk, hn⟩
      have hkin : ∀ᶠ t in 𝓝[<] (1 : ℝ), (t • z.1, z.2) ∈ K :=
        htz.eventually (mem_interior_iff_mem_nhds.mp hint)
      have hv : Tendsto (fun t : ℝ => V (t • z.1)) (𝓝[<] 1) (𝓝 (V z.1)) :=
        (hV.continuousAt ((levelLimit_open d).mem_nhds hx)).tendsto.comp htx
      have hexp : Tendsto (fun t : ℝ => Real.exp (-V (t • z.1)))
          (𝓝[<] 1) (𝓝 (Real.exp (-V z.1))) :=
        (Real.continuous_exp.tendsto _).comp hv.neg
      have he : weighted K V z =
          Real.exp (-V z.1) / ∫ w, rawWeight K V w := by
        unfold weighted
        rw [levelLimit_raw_mem V hk hx]
      rw [he]
      refine (hexp.div_const (∫ w, rawWeight K V w)).congr' ?_
      filter_upwards [hkin, hevent] with t hkt hxt
      rw [levelLimit_cut_mem _ t z hx]
      unfold weighted
      rw [levelLimit_raw_mem V hkt hxt]
    · have hkout : ∀ᶠ t in 𝓝[<] (1 : ℝ), (t • z.1, z.2) ∉ K :=
        htz.eventually (h.body.compact.isClosed.isOpen_compl.mem_nhds hk)
      have he : weighted K V z = 0 := by
        unfold weighted
        rw [levelLimit_raw_notMem V hk, zero_div]
      rw [he]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hkout] with t hkt
      rw [levelLimit_cut_mem _ t z hx]
      unfold weighted
      rw [levelLimit_raw_notMem V hkt, zero_div]
  · have he : weighted K V z = 0 := by
      simp [weighted, rawWeight, Set.indicator, hx]
    rw [he]
    have he' : ∀ t, levelLimit_cut (weighted K V) t z = 0 := by
      intro t
      simp [levelLimit_cut, Set.indicator, hx]
    simp only [he']
    exact tendsto_const_nhds

set_option maxHeartbeats 800000 in
private lemma levelLimit_cut_control {d k : ℕ} {K : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (h : BodyData K V)
    (hp : EvenLogConcaveDensity (weighted K V)) :
    levelLimit_control (weighted K V) (levelLimit_cut (weighted K V)) := by
  obtain ⟨B, hB⟩ := h.bounded
  let M := Real.exp B / |∫ w, rawWeight K V w|
  let S := cube d ×ˢ (Prod.snd '' K)
  have hS : IsCompact S :=
    (levelLimit_cube d).prod (h.body.compact.image continuous_snd)
  have hM : ∀ z, |weighted K V z| ≤ M := by
    intro z
    unfold weighted
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    by_cases hz : z ∈ K ∧ z.1 ∈ openCube d
    · have he : rawWeight K V z = Real.exp (-V z.1) := by
        simp [rawWeight, Set.indicator, hz.1, hz.2]
      rw [he, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hB z.1 hz.2))
    · have he : rawWeight K V z = 0 := by
        simp [rawWeight, Set.indicator, hz]
      rw [he, abs_zero]
      exact (Real.exp_pos _).le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK : ∀ z, z ∉ K → weighted K V z = 0 := by
    intro z hz
    simp [weighted, rawWeight, Set.indicator, hz]
  refine ⟨hp.measurable, ?_, levelLimit_cut_lim h, S, hS, M, ?_, ?_⟩
  · intro t
    have hc : Continuous (fun z : Vec d × Vec k => (t • z.1, z.2)) := by
      fun_prop
    exact (hp.measurable.comp hc.measurable).indicator
      ((levelLimit_open d).measurableSet.prod MeasurableSet.univ)
  · intro z
    refine ⟨hM z, fun hz => hK z ?_⟩
    intro hzk
    have hx : z.1 ∈ cube d := by
      rw [← h.projection]
      exact ⟨z, hzk, rfl⟩
    exact hz ⟨hx, z, hzk, rfl⟩
  · filter_upwards with t
    intro z
    by_cases hx : z.1 ∈ openCube d
    · have he : levelLimit_cut (weighted K V) t z = weighted K V (t • z.1, z.2) := by
        simp [levelLimit_cut, Set.indicator, hx]
      rw [he]
      refine ⟨hM _, fun hz => hK _ ?_⟩
      intro hzk
      exact hz ⟨fun i => (hx i).le, (t • z.1, z.2), hzk, rfl⟩
    · have he : levelLimit_cut (weighted K V) t z = 0 := by
        simp [levelLimit_cut, Set.indicator, hx]
      rw [he, abs_zero]
      exact ⟨hM0, fun _ => rfl⟩

private lemma levelLimit_restrict_control {d k : ℕ} {K : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (h : BodyData K V)
    (hp : EvenLogConcaveDensity (weighted K V)) :
    levelLimit_control (weighted K V) (fun t => restrictBase t (weighted K V)) := by
  have he : (fun t => restrictBase t (weighted K V)) =
      fun t z => levelLimit_cut (weighted K V) t z /
        ∫ w, levelLimit_cut (weighted K V) t w :=
    funext fun t => levelLimit_restrict _ t
  rw [he]
  exact levelLimit_normalize (levelLimit_cut_control h hp) hp.mass

private lemma levelLimit_coord {d k : ℕ} (i : Fin d ⊕ Fin k) :
    Continuous (fun z : Vec d × Vec k => jointCoord z i) := by
  cases i with
  | inl i =>
    change Continuous (fun z : Vec d × Vec k => z.1 i)
    fun_prop
  | inr i =>
    change Continuous (fun z : Vec d × Vec k => z.2 i)
    fun_prop

private lemma levelLimit_mean {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u)
    (i : Fin d ⊕ Fin k) :
    Tendsto (fun t => jointMean (u t) i) (𝓝[<] (1 : ℝ)) (𝓝 (jointMean p i)) := by
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds
  exact levelLimit_integral hu hz hz (fun w => jointCoord w.1 i * w.2.1)
    (((levelLimit_coord i).comp continuous_fst).mul continuous_snd.fst)
    (by simp)

private lemma levelLimit_cov_entry {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u)
    (i j : Fin d ⊕ Fin k) :
    Tendsto (fun t => jointCov (u t) i j) (𝓝[<] (1 : ℝ))
      (𝓝 (jointCov p i j)) := by
  refine levelLimit_integral hu (levelLimit_mean hu i) (levelLimit_mean hu j)
    (fun w => (jointCoord w.1 i - w.2.2.2.1) *
      (jointCoord w.1 j - w.2.2.2.2) * w.2.1) ?_ (by simp)
  exact ((((levelLimit_coord i).comp continuous_fst).sub
    continuous_snd.snd.snd.fst).mul
    (((levelLimit_coord j).comp continuous_fst).sub
      continuous_snd.snd.snd.snd)).mul continuous_snd.fst

set_option backward.isDefEq.respectTransparency false in
private lemma levelLimit_det {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u) :
    Tendsto (fun t => (jointCov (u t)).det) (𝓝[<] (1 : ℝ))
      (𝓝 (jointCov p).det) := by
  have hmat : Tendsto (fun t => jointCov (u t)) (𝓝[<] (1 : ℝ))
      (𝓝 (jointCov p)) := by
    change Tendsto
      (fun t (i j : Fin d ⊕ Fin k) => jointCov (u t) i j)
      (𝓝[<] (1 : ℝ)) (𝓝 (fun i j => jointCov p i j))
    exact tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mpr fun j => levelLimit_cov_entry hu i j
  have hc : Continuous
      (fun A : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ => A.det) := by
    fun_prop
  exact (hc.tendsto _).comp hmat

private lemma levelLimit_entropy {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u) :
    Tendsto (fun t => entropy (u t)) (𝓝[<] (1 : ℝ)) (𝓝 (entropy p)) := by
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds
  have hc : Continuous
      (fun w : (Vec d × Vec k) × ℝ × ℝ × ℝ × ℝ =>
        w.2.1 * Real.log w.2.1) :=
    Real.continuous_mul_log.comp continuous_snd.fst
  exact (levelLimit_integral hu hz hz _ hc (by simp)).neg

private lemma levelLimit_jointGap {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u)
    (hdet : (jointCov p).det ≠ 0) :
    Tendsto (fun t => jointGap (u t)) (𝓝[<] (1 : ℝ)) (𝓝 (jointGap p)) := by
  have hlog : Tendsto (fun t => Real.log (jointCov (u t)).det)
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.log (jointCov p).det)) :=
    (Real.continuousAt_log hdet).tendsto.comp (levelLimit_det hu)
  unfold jointGap
  exact ((tendsto_const_nhds.mul (levelLimit_entropy hu)).sub
    tendsto_const_nhds).sub hlog

private lemma levelLimit_tv {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {u : ℝ → Vec d × Vec k → ℝ} (hu : levelLimit_control p u) :
    Tendsto (fun t => tv p (u t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds
  have hlim := levelLimit_integral hu hz hz
    (fun w => |w.2.2.1 - w.2.1|) (by fun_prop) (by simp)
  simpa [tv] using hlim.div_const (2 : ℝ)

private lemma levelLimit_reference_compact {d k : ℕ} {ι : Type} [Fintype ι]
    {s : ι → ℕ} {R : (i : ι) → Set (Vec (s i))} (hR : ∀ i, ConvexBody (R i))
    (T : (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k)) :
    IsCompact (T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i}) := by
  have hprod : IsCompact {w : Sum' s | ∀ i, w i ∈ R i} := by
    have he : {w : Sum' s | ∀ i, w i ∈ R i} = Set.pi univ R := by
      ext w
      simp [Set.mem_pi]
    rw [he]
    exact isCompact_univ_pi fun i => (hR i).compact
  have hP : IsCompact {w : Vec d × Sum' s | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i} :=
    (levelLimit_cube d).prod hprod
  exact hP.image T.toContinuousLinearEquiv.continuous

private lemma levelLimit_unif_integrable {d k : ℕ} {A : Set (Vec d × Vec k)}
    (hA : IsCompact A) : Integrable (unif A) := by
  have hi : IntegrableOn (fun _ : Vec d × Vec k => (volume.real A)⁻¹) A :=
    continuous_const.continuousOn.integrableOn_compact hA
  unfold unif
  exact (integrable_indicator_iff hA.measurableSet).mpr hi

private lemma levelLimit_dist {d k : ℕ} {p q : Vec d × Vec k → ℝ}
    (hp : Integrable p) (hq : Integrable q) {ι : Type} [Fintype ι]
    {s : ι → ℕ} {R : (i : ι) → Set (Vec (s i))} (hR : ∀ i, ConvexBody (R i)) :
    distImages p s R ≤ distImages q s R + tv p q := by
  classical
  let I := (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k)
  let P : Set (Vec d × Sum' s) := {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i}
  by_cases hI : Nonempty I
  · letI : Nonempty I := hI
    apply sub_le_iff_le_add.mp
    change distImages p s R - tv p q ≤ ⨅ T : I, tv q (unif (T '' P))
    apply le_ciInf
    intro T
    have hle : distImages p s R ≤ tv p (unif (T '' P)) := by
      change (⨅ U : I, tv p (unif (U '' P))) ≤ tv p (unif (T '' P))
      refine ciInf_le ?_ T
      refine ⟨0, ?_⟩
      rintro _ ⟨U, rfl⟩
      exact tv_nonneg _ _
    have hi : Integrable (unif (T '' P)) :=
      levelLimit_unif_integrable (levelLimit_reference_compact hR T)
    apply sub_le_iff_le_add.mpr
    exact hle.trans ((tv_triangle hp hq hi).trans_eq (add_comm _ _))
  · have he : distImages p s R = distImages q s R := by
      change (⨅ T : I, tv p (unif (T '' P))) = ⨅ T : I, tv q (unif (T '' P))
      apply congrArg (fun f : I → ℝ => iInf f)
      funext T
      exact (hI ⟨T⟩).elim
    rw [he]
    exact le_add_of_nonneg_right (tv_nonneg _ _)

/-- Passing to the whole body. -/
theorem level_limit {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (h : BodyData K V) (hf : nearness (weighted K V) ≠ ⊤) :
    Tendsto (fun t : ℝ => Delta (weighted (shrink t K) fun x => V (t • x))) (𝓝[<] 1)
        (𝓝 (Delta (weighted K V))) ∧
      Tendsto (fun t : ℝ => jointGap (weighted (shrink t K) fun x => V (t • x))) (𝓝[<] 1)
        (𝓝 (jointGap (weighted K V))) ∧
      ∀ (ι : Type) [Fintype ι] (s : ι → ℕ) (R : (i : ι) → Set (Vec (s i))),
        (∀ i, ConvexBody (R i)) → ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[<] (1 : ℝ),
          distImages (weighted K V) s R ≤
            distImages (weighted (shrink t K) fun x => V (t • x)) s R + δ := by
  obtain ⟨hp, hb, _⟩ := weighted_spec hd hk h
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 :=
    self_mem_nhdsWithin
  have heq : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      restrictBase t (weighted K V) = weighted (shrink t K) (fun x => V (t • x)) := by
    filter_upwards [hpos, hlt] with t ht ht'
    exact levelLimit_eq hp ht ht'
  have hu := levelLimit_restrict_control h hp
  have hdet : (jointCov (weighted K V)).det ≠ 0 :=
    (finite_integrals hd hk hp hb hf).2.2.2.1.det_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine (restrictBase_tendsto hd hk hp hb hf).2.1.congr' ?_
    filter_upwards [heq] with t ht
    exact congrArg Delta ht
  · refine (levelLimit_jointGap hu hdet).congr' ?_
    filter_upwards [heq] with t ht
    exact congrArg jointGap ht
  · intro ι inst s R hR δ hδ
    have htv := levelLimit_tv hu
    have hsmall : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        tv (weighted K V) (restrictBase t (weighted K V)) < δ :=
      htv.eventually (Iio_mem_nhds hδ)
    filter_upwards [hpos, hlt, heq, hsmall] with t ht ht' he hs
    rw [← he]
    have hq := (restrictBase_regular hd hk hp hb hf ht ht').2.1
    exact (levelLimit_dist (levelLimit_integrable hp)
      (levelLimit_integrable hq) hR).trans (add_le_add le_rfl hs.le)

end CubeMarginal
