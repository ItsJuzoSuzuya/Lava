-- Lava support for Neovim 0.11+: filetype, syntax and the language server.
--
-- Load it from your config, for example in ~/.config/nvim/plugin/lava.lua:
--
--   dofile("/home/nick/Lava/editors/nvim/lava.lua")
--
-- The server is the `lava` command if it's installed, otherwise the release
-- build of this repository (`cargo build --release`).

local root = vim.fn.fnamemodify(debug.getinfo(1, "S").source:sub(2), ":h:h:h")

-- Syntax highlighting and buffer settings live next to this file
vim.opt.runtimepath:append(root .. "/editors/nvim")
vim.filetype.add({ extension = { lv = "lava" } })

local has_cmp, cmp_lsp = pcall(require, "cmp_nvim_lsp")

vim.lsp.config("lava", {
  cmd = { vim.fn.executable("lava") == 1 and "lava" or root .. "/target/release/lava", "lsp" },
  filetypes = { "lava" },
  root_markers = { "main.lv", ".git" },
  capabilities = has_cmp and cmp_lsp.default_capabilities() or nil,
  -- Errors before warnings in signs, virtual text and floats of Lava files
  on_init = function(client)
    vim.diagnostic.config({ severity_sort = true }, vim.lsp.diagnostic.get_namespace(client.id))
  end,
  -- `copy` before struct copies that matter, like `mut s = copy self.span`.
  -- `K` shows the type and docs of what's under the cursor
  on_attach = function(_, bufnr)
    vim.lsp.inlay_hint.enable(true, { bufnr = bufnr })
    vim.keymap.set("n", "K", function() vim.lsp.buf.hover({ border = "rounded" }) end,
      { buffer = bufnr, desc = "Lava: hover" })
  end,
})
vim.lsp.enable("lava")

-- Inlay hints without a background of their own, only their text color.
-- Again after each colorscheme, which sets the group anew
local function plain_inlay_hints()
  local hl = vim.api.nvim_get_hl(0, { name = "LspInlayHint", link = false })
  hl.bg = nil
  hl.ctermbg = nil
  vim.api.nvim_set_hl(0, "LspInlayHint", hl)
end
plain_inlay_hints()
vim.api.nvim_create_autocmd("ColorScheme", { callback = plain_inlay_hints })

-- **bold** and *italic* in `///` doc comments keep the comment's color
local function doc_comment_styles()
  local comment = vim.api.nvim_get_hl(0, { name = "Comment", link = false })
  vim.api.nvim_set_hl(0, "lavaDocBold", vim.tbl_extend("force", comment, { bold = true }))
  vim.api.nvim_set_hl(0, "lavaDocItalic", vim.tbl_extend("force", comment, { italic = true }))
end
doc_comment_styles()
vim.api.nvim_create_autocmd("ColorScheme", { callback = doc_comment_styles })

-- Hovers show Markdown with tree-sitter, which has no Lava parser, so their
-- ```lava blocks would stay plain. This colors them with syntax/lava.vim:
-- each block goes into a hidden Lava buffer, and the groups found there are
-- put on the hover's text. Completion docs need none of it, nvim-cmp shows
-- them with syntax files already
local blocks = vim.api.nvim_create_namespace("lava_blocks")

local function color_block(buf, first, lines)
  local scratch = vim.api.nvim_create_buf(false, true)
  vim.api.nvim_buf_set_lines(scratch, 0, -1, false, lines)
  vim.bo[scratch].syntax = "lava"
  vim.api.nvim_buf_call(scratch, function()
    for row, line in ipairs(lines) do
      -- Runs of one group become one highlight
      local start, group = 0, ""
      for col = 1, #line + 1 do
        local here = col <= #line and vim.fn.synIDattr(vim.fn.synID(row, col, 1), "name") or ""
        if here ~= group then
          if group ~= "" then
            vim.api.nvim_buf_set_extmark(buf, blocks, first + row - 1, start, {
              end_col = col - 1, hl_group = group, priority = vim.hl.priorities.treesitter + 1,
            })
          end
          start, group = col - 1, here
        end
      end
    end
  end)
  vim.api.nvim_buf_delete(scratch, { force = true })
end

local function color_lava_blocks(buf)
  local lines = vim.api.nvim_buf_get_lines(buf, 0, -1, false)
  local i = 1
  while i <= #lines do
    if lines[i]:match("^%s*```lava%s*$") then
      local last = i + 1
      while last <= #lines and not lines[last]:match("^%s*```%s*$") do
        last = last + 1
      end
      color_block(buf, i, vim.list_slice(lines, i + 1, last - 1))
      i = last
    end
    i = i + 1
  end
end

local open_floating_preview = vim.lsp.util.open_floating_preview
vim.lsp.util.open_floating_preview = function(contents, syntax, opts)
  local buf, win = open_floating_preview(contents, syntax, opts)
  if syntax == "markdown" then
    color_lava_blocks(buf)
  end
  return buf, win
end
