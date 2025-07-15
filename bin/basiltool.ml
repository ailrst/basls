open BasilIR
open Basillang
open Basillsp.Process_doc
open Basillsp.Semantic_tokens

let () = Printexc.record_backtrace true

let lexbuf_contents lb =
  let open Lexing in
  let pos = lb.lex_curr_pos in
  let len = lb.lex_buffer_len - lb.lex_curr_pos in
  Bytes.to_string (Bytes.sub lb.lex_buffer pos len)

let pp_lexbuf lb =
  Format.print_string "#<lexbuf:<";
  Format.print_string (lexbuf_contents lb);
  Format.print_string ">>"

let output_graph (s : BasilAST.BasilAST.proc list) =
  let gs = List.map Cfg.graph_of_proc s in
  let f = open_out "beans.dot" in
  List.iter
    (fun (x : Cfg.procedure_rec) -> Cfg.Dot.output_graph f x.graph)
    gs;
  close_out f

let pcount l c =
  let t = Mtime_clock.count c in
  Format.printf "delta, %s, %a\n" l Mtime.Span.pp t;
  Format.print_flush ();
  Mtime_clock.counter ()

let process (s : string) =
  let c = Mtime_clock.counter () in
  let linebreaks = Basillsp.Tokens.linebreaks s in
  let c = pcount "Linebreaks" c in
  let _ = SemanticTokensProcessor.lex_tokens_of_string linebreaks s in
  let _ = pcount "Simple Lex" c in
  let lexbuf = Lexing.from_string s in
  let prog = ParBasilIR.pModuleT LexBasilIR.token lexbuf in
  let c = pcount "Initial parse" c in
  let _ = Processor.process_cast linebreaks prog in
  let c = pcount "Process AST" c in
  let _ = Ast_loader.ast_of_concrete_ast prog in
  let _ = pcount "Load ast" c in
  ()

let read_file f =
  let ic = open_in f in
  let res = In_channel.input_all ic in
  res

let () =
  Printf.printf "hello\n";
  let c = Mtime_clock.counter () in
  let f = Array.get Sys.argv 1 in
  let i = read_file f in
  let _ = pcount "Read file" c in
  process i
