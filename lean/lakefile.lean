import Lake
open Lake DSL

package KomlosSharp

@[default_target]
lean_lib KomlosSharp where
  moreLeanArgs := #["-DwarningAsError=true"]
