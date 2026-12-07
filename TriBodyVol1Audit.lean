import Lean

open Lean

private def targets : List (String × Name) :=
  [ ("IVV-TB1-01", `TriBodyVol1.knuth_twosum_algebraic_closure)
  , ("IVV-TB1-01", `TriBodyVol1.knuth_twosum_exact_v_branch)
  , ("IVV-TB1-01", `TriBodyVol1.veltkamp_twoprod_53bit_exact)
  , ("IVV-TB1-01", `TriBodyVol1.twoprod_concrete_pi_e_exact)
  , ("IVV-TB1-03", `TriBodyVol1.sincos_quad_double_unit_preserve)
  , ("IVV-TB1-03", `TriBodyVol1.signed_quadrant_mod4_range)
  , ("IVV-TB1-03", `TriBodyVol1.signed_quadrant_rotate_preserves_norm)
  , ("IVV-TB1-03", `TriBodyVol1.sincos_taylor_remainder_certified)
  , ("IVV-TB1-03", `TriBodyVol1.sincos_taylor_uniform_bound)
  , ("IVV-TB1-02", `TriBodyVol1.mbf20_dirac_lift_ring)
  , ("IVV-TB1-02", `TriBodyVol1.mbf20_dirac_lift_field)
  , ("IVV-TB1-02", `TriBodyVol1.dirac_second_class_poisson_bracket)
  , ("IVV-TB1-02", `TriBodyVol1.dirac_sphere_orthogonal_preservation)
  , ("IVV-TB1-03", `TriBodyVol1.bf_s2_init_orthonormal)
  , ("IVV-TB1-03", `TriBodyVol1.burdet_ferrandiz_exact_harmonic_energy)
  , ("IVV-TB1-03", `TriBodyVol1.gl3_exact_through_degree5)
  , ("IVV-TB1-04", `TriBodyVol1.yoshida4_order_and_cbrt2_certified)
  , ("IVV-TB1-04", `TriBodyVol1.cbrt2_4step_from_5_over_4_certified)
  , ("IVV-TB1-04", `TriBodyVol1.mikkola_logh_leapfrog_reversible)
  , ("IVV-TB1-04", `TriBodyVol1.mikkola_logh_two_body_exact_energy)
  , ("IVV-TB1-04", `TriBodyVol1.tao_coupling_preserves_divergence_and_diagonal)
  , ("IVV-TB1-05", `TriBodyVol1.ks_hopf_norm_identity)
  , ("IVV-TB1-05", `TriBodyVol1.ks_matrix_orthogonality)
  , ("IVV-TB1-05", `TriBodyVol1.ks_bilinear_skew_matrix_form)
  , ("IVV-TB1-05", `TriBodyVol1.ks_bilinear_involution_zero)
  , ("IVV-TB1-05", `TriBodyVol1.ks_harmonic_jb_invariant_general)
  , ("IVV-TB1-05", `TriBodyVol1.ks_piecewise_lift_right_inverse)
  , ("IVV-PNT-TB1-01", `TriBodyVol1.stormer_verlet_all_steps_det_one)
  , ("IVV-PNT-TB1-02", `TriBodyVol1.geoid_10um_certified_floor)
  , ("IVV-PNT-TB1-02", `TriBodyVol1.battin_encke_and_triangular_closure_exact)
  , ("IVV-TB1-02", `TriBodyVol1.jacobi4_bilinear_splitting)
  , ("IVV-TB1-02", `TriBodyVol1.jacobi4_kinetic_and_angular_momentum_splitting)
  , ("IVV-TB1-03", `TriBodyVol1.bf_s2_symplectic_omega_and_group_law)
  , ("IVV-TB1-04", `TriBodyVol1.mikkola_yoshida4_reversible)
  , ("IVV-TB1-04", `TriBodyVol1.yoshida4_bch_order4_vanishing)
  , ("IVV-TB1-04", `TriBodyVol1.burrau_pythagorean_h0_certified)
  , ("IVV-TB1-04", `TriBodyVol1.caledonian_and_fig8_zero_momentum)
  , ("IVV-ND-TB1-01", `TriBodyVol1.geoid_10um_vs_87sr_clock_margin)
  , ("IVV-ND-TB1-01", `TriBodyVol1.ltcl_2024_secular_bias_certified)
  , ("IVV-TB1-05", `TriBodyVol1.d106_close_encounter_floor_certified)
  ]

private def jsonRow (gate : String) (nm : Name) (axs : List Name) : String :=
  let axStr := String.intercalate ", " (axs.map fun a => "\"" ++ a.toString ++ "\"")
  "    {\"gate\": \"" ++ gate ++ "\", \"theorem\": \"" ++ nm.toString ++
  "\", \"status\": \"KERNEL_ONLY\", \"axioms\": [" ++ axStr ++ "]}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TriBodyVol1 }] {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut rows : List String := []
  let mut passed : Nat := 0
  for (gate, nm) in targets do
    let some _ := env.find? nm
      | throw <| IO.userError ("MISSING THEOREM: " ++ nm.toString)
    let (axioms, _) ← ((Lean.collectAxioms nm : CoreM (Array Name))).toIO
      { fileName := "TriBodyVol1Audit.lean", fileMap := FileMap.ofString "" } { env := env }
    for ax in axioms do
      if !(ax ∈ allowed) then
        throw <| IO.userError ("FORBIDDEN AXIOM " ++ ax.toString ++ " in " ++ nm.toString)
    rows := rows ++ [jsonRow gate nm axioms.toList]
    passed := passed + 1
    IO.println s!"PASS [{gate}] {nm} : axioms = {axioms.toList}"
  IO.FS.createDirAll "generated"
  let body := String.intercalate ",\n" rows
  let manifest :=
    "{\n" ++
    "  \"archive\": \"TriBody-Vol1-Lean-Verification-Final\",\n" ++
    "  \"lean_version\": \"4.36.0\",\n" ++
    "  \"preprint_doi\": \"10.5281/zenodo.24883017\",\n" ++
    "  \"software_doi\": \"10.5281/zenodo.24912920\",\n" ++
    "  \"audited_count\": " ++ toString passed ++ ",\n" ++
    "  \"total_targets\": " ++ toString targets.length ++ ",\n" ++
    "  \"kernel_only\": true,\n" ++
    "  \"theorems\": [\n" ++ body ++ "\n  ]\n}\n"
  IO.FS.writeFile "generated/proof-manifest.json" manifest
  IO.println ("VERIFIED " ++ toString passed ++ "/" ++ toString targets.length ++ " TriBodyVol1 KERNEL_ONLY -> generated/proof-manifest.json")
